{-# LANGUAGE PatternGuards #-}
module Unify(Unify(..), mayUnify, mayUnifyScoped, isUntouchable, isUnSatSyn, matchList) where
import Data.List(foldl', genericLength, genericSplitAt)
import Data.Maybe(isJust)
import qualified Data.Set as S
import Changed(Changed(..), changed2, changedOr, changedOrId)
import Id(getIdPosition)
import Type
import Subst
import CType
import Pred(Instantiate(..), expandSyn)
import PreIds(idTStrCat, idTNumToStr)
import ErrorUtil(internalError)
import Util(fastNub)

-- For tracing
import PFPrint
import Util(traces)
import IOUtil(progArgs)

doRTrace :: Bool
doRTrace = elem "-trace-type" progArgs
rtrace :: String -> a -> a
rtrace s x = if doRTrace then traces s x else x

mkBoundSet :: [TyVar] -> S.Set TyVar
mkBoundSet [] = S.empty
mkBoundSet vs = S.fromList vs

-- An unsolved outer metavariable allocated before an active local-equality
-- scope (tv_num < m, not a rigid bound variable) must not be unified or
-- appear in deferred residual equalities inside that scope.
isUntouchable :: Maybe Int -> [TyVar] -> TyVar -> Bool
isUntouchable (Just m) bound_tyvars v =
    tv_num v >= 0 && tv_num v < m && v `notElem` bound_tyvars
isUntouchable Nothing _ _ = False

isUntouchSet :: Maybe Int -> S.Set TyVar -> TyVar -> Bool
isUntouchSet (Just m) boundSet v =
    tv_num v >= 0 && tv_num v < m && S.notMember v boundSet
isUntouchSet Nothing _ _ = False

isFixedSet :: Maybe Int -> S.Set TyVar -> TyVar -> Bool
isFixedSet mMark boundSet v =
    tv_num v == boundTyVarNo || S.member v boundSet || isUntouchSet mMark boundSet v

isStrTFunAp :: Type -> Bool
isStrTFunAp (TAp f _) =
    case leftCon f of
      Just i -> i == idTStrCat || i == idTNumToStr
      Nothing -> False
isStrTFunAp _ = False

splitTApFast :: Type -> (Type, [Type])
splitTApFast t0 = walk t0 []
  where
    walk (TAp f a) acc = walk f (a : acc)
    walk f         acc = (f, acc)

isSatSyn :: Type -> Bool
isSatSyn t =
    case splitTApFast t of
      (TCon (TyCon _ _ (TItype n _)), as) -> genericLength as >= n
      _ -> False

stepSatSynOrId :: Type -> Type
stepSatSynOrId t =
    case splitTApFast t of
      (TCon (TyCon synId _ (TItype n body)), as)
        | genericLength as >= n ->
            let (as1, as2) = genericSplitAt n as
                body' = setTypePosition (getIdPosition synId) body
            in  foldl' TAp (inst as1 body') as2
      _ -> t

hasSatSyn :: Type -> Bool
hasSatSyn t@(TAp _ _) =
    let (f, as) = splitTApFast t
    in  case f of
          TCon (TyCon _ _ (TItype n _)) | genericLength as >= n -> True
          _ -> hasSatSyn f || any hasSatSyn as
hasSatSyn (TCon (TyCon _ _ (TItype 0 _))) = True
hasSatSyn _ = False

expandSatSyns :: Type -> Type
expandSatSyns = changedOrId go
  where
    go (TCon (TyCon synId _ (TItype 0 body))) =
        let stepped = setTypePosition (getIdPosition synId) body
        in  Changed (changedOr stepped (go stepped))
    go t@(TAp _ _) =
        let (f, as) = splitTApFast t
        in  case f of
              TCon (TyCon synId _ (TItype n body))
                | genericLength as >= n ->
                    let (as1, as2) = genericSplitAt n as
                        body' = setTypePosition (getIdPosition synId) body
                        stepped = foldl' TAp (inst as1 body') as2
                    in  Changed (changedOr stepped (go stepped))
              _ -> changed2 (foldl' TAp) f as (go f) (goList as)
    go _ = Unchanged
    goList [] = Unchanged
    goList (x : xs) = changed2 (:) x xs (go x) (goList xs)

groundClashPair :: (Type, Type) -> Bool
groundClashPair (TCon (TyNum n1 _), TCon (TyNum n2 _)) = n1 /= n2
groundClashPair (TCon (TyStr s1 _), TCon (TyStr s2 _)) = s1 /= s2
groundClashPair _ = False

finalizeScopedSet :: Maybe Int -> S.Set TyVar -> (Subst, [(Type, Type)]) -> Maybe (Subst, [(Type, Type)])
finalizeScopedSet _ _ res@(_, []) = Just res
finalizeScopedSet mMark boundSet (s, eqs0) =
    let isUntouch = isUntouchSet mMark boundSet
        normOne (l, r) =
            let l' = expandSyn (if isNullSubst s then l else apSub s l)
                r' = expandSyn (if isNullSubst s then r else apSub s r)
            in  (l', r')
        normPairs = fastNub [ pr
                            | raw <- eqs0
                            , let pr@(l', r') = normOne raw
                            , l' /= r' ]
        untouchableHit (l', r') =
            any isUntouch (tv l') || any isUntouch (tv r')
    in  if isJust mMark && (any groundClashPair normPairs || any untouchableHit normPairs)
        then Nothing
        else Just (s, normPairs)

class Unify t where
    mgu :: [TyVar] {- bound type vars: don't substitute -}
        -- result: list of substitutions and required type equalities
        -> t -> t -> Maybe (Subst, [(Type, Type)])
    mguScoped :: Maybe Int -> [TyVar]
              -> t -> t -> Maybe (Subst, [(Type, Type)])
    -- Variant for checks that ask "could these ever be equal under
    -- some instantiation?" rather than "unify these now": a bound
    -- variable may be bound to a type that is not a variable.  The
    -- bound set still decides which of two variables gets bound (so
    -- callers that inspect the result's domain, such as the
    -- instance-overlap check, still see which variables are bound),
    -- two distinct bound variables still do not unify, and numeric,
    -- type-function, and quantified positions give equalities without
    -- exposing internal quantifier skolems.  Its substitution must
    -- never be committed globally (callers such as matchTopIsReducible
    -- only apply it locally to trial-normalize determined positions).
    mguModal :: [TyVar] -> t -> t -> Maybe (Subst, [(Type, Type)])
    -- Conservative possibility probe with fixed enclosing bound variables:
    -- keeps bound_tyvars rigid while allowing pending residuals (including
    -- quantified TForall residuals).  Call it through mayUnify or
    -- mayUnifyScoped, which return only a Bool, so that pending residuals
    -- cannot be consumed as solved unifiers.
    mguPending :: Maybe Int -> [TyVar] -> t -> t -> Maybe (Subst, [(Type, Type)])

mayUnify :: Unify t => [TyVar] -> t -> t -> Bool
mayUnify = mayUnifyScoped Nothing

mayUnifyScoped :: Unify t => Maybe Int -> [TyVar] -> t -> t -> Bool
mayUnifyScoped mMark bound_tyvars x y = isJust (mguPending mMark bound_tyvars x y)

instance Unify Type where
    mgu bvs              = mguWork True  True  Nothing  (mkBoundSet bvs)
    mguScoped mMark bvs  = mguWork True  True  mMark    (mkBoundSet bvs)
    mguModal bvs         = mguWork False False Nothing  (mkBoundSet bvs)
    mguPending mMark bvs = mguWork True  False mMark    (mkBoundSet bvs)

-- Short-circuit reflexive equality first, and commit syntactic unification on
-- type synonyms only when it succeeds with zero residual equalities (preserving
-- touchable parameter inference on synonyms such as `RFIndex` and `TLMId`).
-- Whenever syntactic unification fails or would emit deferred residual
-- equalities (for example on a parameter-dropping or non-injective synonym at
-- distinct rigid `KNum` or stuck-ATF arguments), expand saturated synonyms
-- rather than demanding equality of the unexpanded synonym arguments.
mguWork :: Bool -> Bool -> Maybe Int -> S.Set TyVar -> Type -> Type -> Maybe (Subst, [(Type, Type)])
mguWork respectBVs rejectSkolEqs mMark boundSet t1 t2
    | t1 == t2 = Just (nullSubst, [])
    | otherwise =
        case mguWorkSyntactic respectBVs rejectSkolEqs mMark boundSet t1 t2 of
          res@(Just (_, [])) -> res
          res
            | isSatSyn t1 || isSatSyn t2 ->
                let t1' = stepSatSynOrId t1
                    t2' = stepSatSynOrId t2
                in  mguWork respectBVs rejectSkolEqs mMark boundSet t1' t2'
            | Nothing <- res
            , hasSatSyn t1 || hasSatSyn t2 ->
                mguWork respectBVs rejectSkolEqs mMark boundSet (expandSatSyns t1) (expandSatSyns t2)
            | otherwise -> res

mguWorkSyntactic :: Bool -> Bool -> Maybe Int -> S.Set TyVar -> Type -> Type -> Maybe (Subst, [(Type, Type)])
-- an unreducable ATF application: identical types unify cleanly (reflexivity);
-- different types generate a deferred equality constraint.
mguWorkSyntactic _ _ mMark boundSet t1 t2
    | isATFAp t1 || isATFAp t2 = atfUnify mMark boundSet t1 t2
mguWorkSyntactic respectBVs rejectSkolEqs mMark boundSet t1 t2
    | isStrTFunAp t1 || isStrTFunAp t2 =
        case sameFunArgs of
          res@(Just _) -> res
          Nothing      -> strTFunUnify mMark boundSet t1 t2
  where
    -- Equal arguments give equal results, so two applications of the same
    -- function unify when their arguments do.  A residual equality alone
    -- would leave the variables of an instantiated signature unbound.
    sameFunArgs =
        case (splitTAp t1, splitTAp t2) of
          ((TCon c1, as1), (TCon c2, as2))
            | c1 == c2 && length as1 == length as2 -> unifyArgs as1 as2
          _ -> Nothing
    unifyArgs (a : as) (b : bs) = do
        (s1, eqs1) <- mguWork respectBVs rejectSkolEqs mMark boundSet a b
        (s2, eqs2) <- unifyArgs (apSub s1 as) (apSub s1 bs)
        finalizeScopedSet mMark boundSet (s2 @@ s1, eqs1 ++ eqs2)
    unifyArgs _ _ = Just (nullSubst, [])
mguWorkSyntactic _ _ mMark boundSet t1 t2
    | kind t1 == KNum =
  case kind t2 of
    KNum -> numUnify mMark boundSet t1 t2
    _ -> internalError("unify kind mismatch: " ++ ppReadable(t1, kind t1, t2, kind t2))
mguWorkSyntactic respectBVs rejectSkolEqs mMark boundSet (TAp l r) (TAp l' r') = do
    (s1, eqs1) <- mguWork respectBVs rejectSkolEqs mMark boundSet l l'
    (s2, eqs2) <- mguWork respectBVs rejectSkolEqs mMark boundSet (apSub s1 r) (apSub s1 r')
    finalizeScopedSet mMark boundSet (s2 @@ s1, eqs1 ++ eqs2)
-- don't substitute a variable for itself
mguWorkSyntactic _ _ mMark boundSet tu@(TVar u) tv@(TVar v) =
    varUnify mMark boundSet u v tu tv
-- A bound (rigid, signature-quantified) variable is never
-- substituted during typechecking: its binder fixes it.
-- At value kinds a rigid variable cannot equal any non-variable
-- structure -- the function-headed forms that could still compute
-- to it are routed to atfUnify/numUnify above -- so this is a
-- unification failure outright: a type mismatch at the expression
-- unifier; at instance matching, matchFDRow defers the instance
-- when the unguarded unifier succeeds.  (In
-- CtxRed the signature's own variables are not yet in the bound
-- set while it is being reduced, so they remain substitutable
-- there, by design.)
mguWorkSyntactic respectBVs _ mMark boundSet (TVar u) t
    | tv_num u /= boundTyVarNo && (not respectBVs || not (isFixedSet mMark boundSet u)) = varBindWithEqs u t
    | otherwise = Nothing
mguWorkSyntactic respectBVs _ mMark boundSet t (TVar u)
    | tv_num u /= boundTyVarNo && (not respectBVs || not (isFixedSet mMark boundSet u)) = varBindWithEqs u t
    | otherwise = Nothing
mguWorkSyntactic respectBVs rejectSkolEqs mMark boundSet tf1@(TForall vs1 q1@(CQType ps1 _)) tf2@(TForall vs2 q2@(CQType ps2 _))
    -- The variables of a quantifier are named by position (mkTForall), so
    -- the usual case of two equal types needs no instantiation.
    | tf1 == tf2 = Just (nullSubst, [])
    | length vs1 == length vs2
    , map tv_kind vs1 == map tv_kind vs2
    -- which variables take a visible type argument is part of the type
    , map isSynthTyVar vs1 == map isSynthTyVar vs2
    , length ps1 == length ps2
    , map cpred_tc ps1 == map cpred_tc ps2 = do
        let avoidIds = S.unions [S.map getTyVarId boundSet,
                                 allTyVarIds tf1, allTyVarIds tf2]
            skols = freshForallSkolems avoidIds (map tv_kind vs1)
            skolSet = S.fromList skols
            CQType ps1' b1' = replaceTyVarsCQ (zip vs1 (map TVar skols)) q1
            CQType ps2' b2' = replaceTyVarsCQ (zip vs2 (map TVar skols)) q2
            lhsTys = map expandSyn (b1' : concatMap cpred_args ps1')
            rhsTys = map expandSyn (b2' : concatMap cpred_args ps2')
            unifySeq _ [] [] = Just (nullSubst, [])
            unifySeq bnd (x:xs) (y:ys) = do
                (s1, eqs1) <- mguWork respectBVs rejectSkolEqs mMark bnd x y
                let xs' = if isNullSubst s1 then xs else apSub s1 xs
                    ys' = if isNullSubst s1 then ys else apSub s1 ys
                (s2, eqs2) <- unifySeq bnd xs' ys'
                return (s2 @@ s1, fastNub (eqs1 ++ eqs2))
            unifySeq _ _ _ = Nothing
        (s, eqs) <- unifySeq (S.union skolSet boundSet) lhsTys rhsTys
        let eqs' = [ (l', r')
                   | (l, r) <- eqs
                   , let l' = expandSyn (if isNullSubst s then l else apSub s l)
                         r' = expandSyn (if isNullSubst s then r else apSub s r)
                   , l' /= r' ]
            mentionsSkol (l', r') = any (`S.member` skolSet) (tv l' ++ tv r')
            substEscaped = any (`S.member` skolSet) (getSubstDomain s ++ getSubstRange s)
            hasSkolEqs = any mentionsSkol eqs'
            outerEqs = filter (not . mentionsSkol) eqs'
            -- An equality on the quantifier's own variables can only come
            -- to hold by instantiating another variable in it.  Without
            -- one it never holds.
            canBind v = tv_num v /= boundTyVarNo &&
                        (not respectBVs || not (isFixedSet mMark boundSet v))
            neverHolds eq@(l', r') = mentionsSkol eq && not (any canBind (tv l' ++ tv r'))
            tf1' = if isNullSubst s then tf1 else apSub s tf1
            tf2' = if isNullSubst s then tf2 else apSub s tf2
        if substEscaped || (rejectSkolEqs && hasSkolEqs) || any neverHolds eqs'
          then Nothing
          else do
            (sOut, checkedOuter) <- finalizeScopedSet mMark boundSet (s, outerEqs)
            return (sOut, if hasSkolEqs then (tf1', tf2') : checkedOuter else checkedOuter)
mguWorkSyntactic _ _ _ _ (TCon tc1) (TCon tc2) | tc1 == tc2 = Just (nullSubst, [])
mguWorkSyntactic _ _ _ _ _ _ = Nothing

emitResidualEq :: Maybe Int -> S.Set TyVar -> Type -> Type -> Maybe (Subst, [(Type, Type)])
emitResidualEq mMark boundSet t1 t2 =
    let t1' = expandSyn t1
        t2' = expandSyn t2
    in  if t1' == t2'
        then Just (nullSubst, [])
        else if isJust mMark && groundClashPair (t1', t2')
             || any (isUntouchSet mMark boundSet) (tv t1')
             || any (isUntouchSet mMark boundSet) (tv t2')
        then Nothing
        else Just (nullSubst, [(t1', t2')])

atfUnify :: Maybe Int -> S.Set TyVar -> Type -> Type -> Maybe (Subst, [(Type, Type)])
atfUnify _ _ t1 t2
    | t1 == t2 = Just (nullSubst, [])
-- prefer an equality constraint to unifying a bound type variable
-- or defining a variable in terms of itself
atfUnify mMark boundSet (TVar u) t
    | not (isFixedSet mMark boundSet u) && u `notElem` tv t = varBindWithEqs u t
atfUnify mMark boundSet t (TVar u)
    | not (isFixedSet mMark boundSet u) && u `notElem` tv t = varBindWithEqs u t
atfUnify mMark boundSet t1 t2 = emitResidualEq mMark boundSet t1 t2

strTFunUnify :: Maybe Int -> S.Set TyVar -> Type -> Type -> Maybe (Subst, [(Type, Type)])
strTFunUnify _ _ t1 t2
    | t1 == t2 = Just (nullSubst, [])
strTFunUnify _ _ (TCon (TyStr s1 _)) (TCon (TyStr s2 _))
    | s1 /= s2 = Nothing
strTFunUnify mMark boundSet (TVar u) t
    | not (isFixedSet mMark boundSet u) && u `notElem` tv t = varBindWithEqs u t
strTFunUnify mMark boundSet t (TVar u)
    | not (isFixedSet mMark boundSet u) && u `notElem` tv t = varBindWithEqs u t
strTFunUnify mMark boundSet t1 t2 = emitResidualEq mMark boundSet t1 t2

numUnify :: Maybe Int -> S.Set TyVar -> Type -> Type -> Maybe (Subst, [(Type, Type)])
numUnify _ _ t1 t2
    | t1 == t2 = Just (nullSubst, [])
numUnify _ _ (TCon (TyNum n1 _)) (TCon (TyNum n2 _))
    | n1 /= n2 = Nothing
numUnify mMark boundSet tu@(TVar u) tv@(TVar v) =
    case varUnify mMark boundSet u v tu tv of
      Nothing -> emitResidualEq mMark boundSet tu tv
      res@(Just _) -> res
-- prefer an equality constraint to unifying a bound type variable
-- or defining a variable in terms of itself
numUnify mMark boundSet (TVar u) t
    | not (isFixedSet mMark boundSet u) && u `notElem` tv t = varBindWithEqs u t
numUnify mMark boundSet t (TVar u)
    | not (isFixedSet mMark boundSet u) && u `notElem` tv t = varBindWithEqs u t
numUnify mMark boundSet t1 t2 = emitResidualEq mMark boundSet t1 t2

varUnify :: Maybe Int -> S.Set TyVar -> TyVar -> TyVar -> Type -> Type -> Maybe (Subst, [(Type, Type)])
varUnify _ _ u v _ _
    | u == v = Just (nullSubst, [])
varUnify mMark boundSet u v tu tv
    -- don't substitute one bound or untouchable var for another
    | isFixedSet mMark boundSet u, isFixedSet mMark boundSet v = Nothing
    -- don't substitute a bound or untouchable var with a touchable var
    | isFixedSet mMark boundSet u = varBindWithEqs v tu
    | isFixedSet mMark boundSet v = varBindWithEqs u tv
varUnify _ _ u@(TyVar _ nu _) v@(TyVar _ nv _) tu tv
    | (isGeneratedTVar u) && (isGeneratedTVar v) =
        case (compare nu nv) of
          GT -> varBindWithEqs u tv
          LT -> varBindWithEqs v tu
          EQ -> internalError("don't substitute a variable for itself")
-- varUnify fall-throughs for ctxreduce
    | isGeneratedTVar u = varBindWithEqs u tv
    | isGeneratedTVar v = varBindWithEqs v tu
varUnify _ _ u _ _ tv = varBindWithEqs u tv

instance (Types t, Unify t) => Unify [t] where
    mgu = mguScoped Nothing
    mguScoped mMark bound_tyvars (x:xs) (y:ys) = do
        (s1,eqs1) <- mguScoped mMark bound_tyvars x y
        (s2,eqs2) <- mguScoped mMark bound_tyvars (apSub s1 xs) (apSub s1 ys)
        finalizeScopedSet mMark (mkBoundSet bound_tyvars) (s2 @@ s1, eqs1 ++ eqs2)
    mguScoped _ _ [] [] = return (nullSubst, [])
    mguScoped _ _ _  _  = Nothing
    mguModal bound_tyvars (x:xs) (y:ys) = do
        (s1,eqs1) <- mguModal bound_tyvars x y
        (s2,eqs2) <- mguModal bound_tyvars (apSub s1 xs) (apSub s1 ys)
        return (s2 @@ s1, fastNub (eqs1 ++ eqs2))
    mguModal _ [] [] = return (nullSubst, [])
    mguModal _ _  _  = Nothing
    mguPending mMark bound_tyvars (x:xs) (y:ys) = do
        (s1,eqs1) <- mguPending mMark bound_tyvars x y
        (s2,eqs2) <- mguPending mMark bound_tyvars (apSub s1 xs) (apSub s1 ys)
        finalizeScopedSet mMark (mkBoundSet bound_tyvars) (s2 @@ s1, eqs1 ++ eqs2)
    mguPending _ _ [] [] = return (nullSubst, [])
    mguPending _ _ _  _  = Nothing

varBindWithEqs :: TyVar -> Type -> Maybe (Subst, [(Type, Type)])
varBindWithEqs u t = fmap no_eqs $ varBind u t
 where no_eqs s = (s,[])

varBind :: TyVar -> Type -> Maybe Subst
varBind u t | t == TVar u      = Just nullSubst
            | isUnSatSyn t     = Nothing
            | u `elem` tv t    = Nothing
            | kind u == kind t = Just (u +-> t)
            | otherwise        = Nothing

-- Cannot allow a variable to be bound to an unsaturated type synonym.
isUnSatSyn :: Type -> Bool
isUnSatSyn t = isUnSatSyn' t 0
isUnSatSyn' :: Type -> Integer -> Bool
isUnSatSyn' (TCon (TyCon _ _ (TItype n _))) args = n > args
isUnSatSyn' (TAp f a) args = isUnSatSyn' f (args + 1)
isUnSatSyn' _  _ = False

match :: Type -> Type -> Maybe Subst
match (TAp l r) (TAp l' r') = rtrace ("match: TAp: " ++ ppReadable (l,r)) $ do
    sl <- match l l'
    sr <- match r r'
    rtrace ("match: TAp result:  " ++ ppReadable (merge sl sr, sl, sr)) $ merge sl sr
match (TVar u1)  (TVar u2)  | u1 == u2         =
   rtrace ("match: Var, Var: " ++ ppReadable (u1, u2))  $ Just nullSubst
match (TVar u)   t          | tv_num u /= boundTyVarNo && kind u == kind t =
   rtrace ("match: Var, oth: " ++ ppReadable (u,t))     $ Just (u +-> t)
match tf1@(TForall vs1 q1@(CQType ps1 _)) tf2@(TForall vs2 q2@(CQType ps2 _))
    | length vs1 == length vs2
    , map tv_kind vs1 == map tv_kind vs2
    , map isSynthTyVar vs1 == map isSynthTyVar vs2
    , length ps1 == length ps2
    , map cpred_tc ps1 == map cpred_tc ps2 = do
        let avoidIds = S.union (allTyVarIds tf1) (allTyVarIds tf2)
            skols = freshForallSkolems avoidIds (map tv_kind vs1)
            skolSet = S.fromList skols
            CQType ps1' b1' = replaceTyVarsCQ (zip vs1 (map TVar skols)) q1
            CQType ps2' b2' = replaceTyVarsCQ (zip vs2 (map TVar skols)) q2
            lhsTys = map expandSyn (b1' : concatMap cpred_args ps1')
            rhsTys = map expandSyn (b2' : concatMap cpred_args ps2')
        if length lhsTys /= length rhsTys
          then Nothing
          else do
            s <- matchList lhsTys rhsTys
            if any (`S.member` skolSet) (getSubstDomain s ++ getSubstRange s)
              then Nothing
              else Just s
match (TCon tc1) (TCon tc2) | tc1 == tc2       =
   rtrace ("match: Con, Con: " ++ ppReadable (tc1,tc2)) $ Just nullSubst
match t1         t2                            =
   rtrace ("match: Nothing: " ++ ppReadable (t1,t2))    $ Nothing

matchList :: [Type] -> [Type] -> Maybe Subst
matchList ts ts' = mergeListWith merge (zipWith match ts ts')
