{-# LANGUAGE PatternGuards #-}
module Unify(Unify(..), mayUnify, matchList) where
import Data.Maybe(isJust)
import qualified Data.Set as S
import Type
import Subst
import CType
import Pred(expandSyn)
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

class Unify t where
    mgu :: [TyVar] {- bound type vars: don't substitute -}
        -- result: list of substitutions and required type equalities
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
    -- quantified TForall residuals).  Call it through mayUnify, which
    -- returns only a Bool, so that pending residuals cannot be consumed
    -- as solved unifiers.
    mguPending :: [TyVar] -> t -> t -> Maybe (Subst, [(Type, Type)])

mayUnify :: Unify t => [TyVar] -> t -> t -> Bool
mayUnify bound_tyvars x y = isJust (mguPending bound_tyvars x y)

instance Unify Type where
    mgu        = mguWork True True
    mguModal   = mguWork False False
    mguPending = mguWork True False

mguWork :: Bool -> Bool -> [TyVar] -> Type -> Type -> Maybe (Subst, [(Type, Type)])
-- an unreducable ATF application: identical types unify cleanly (reflexivity);
-- different types generate a deferred equality constraint.
mguWork _ _ bound_tyvars t1 t2
    | isATFAp t1 || isATFAp t2 = atfUnify bound_tyvars t1 t2
mguWork _ _ bound_tyvars t1 t2
    | kind t1 == KNum =
  case kind t2 of
    KNum -> numUnify bound_tyvars t1 t2
    _ -> internalError("unify kind mismatch: " ++ ppReadable(t1, kind t1, t2, kind t2))
mguWork respectBVs rejectSkolEqs bound_tyvars (TAp l r) (TAp l' r') = do
    (s1, eqs1) <- mguWork respectBVs rejectSkolEqs bound_tyvars l l'
    (s2, eqs2) <- mguWork respectBVs rejectSkolEqs bound_tyvars (apSub s1 r) (apSub s1 r')
    Just (s2 @@ s1, fastNub (eqs1 ++ eqs2))
-- don't substitute a variable for itself
mguWork _ _ bound_tyvars tu@(TVar u) tv@(TVar v) = varUnify bound_tyvars u v tu tv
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
mguWork respectBVs _ bound_tyvars (TVar u) t
    | tv_num u /= boundTyVarNo && (not respectBVs || u `notElem` bound_tyvars) = varBindWithEqs u t
    | otherwise                                                                = Nothing
mguWork respectBVs _ bound_tyvars t (TVar u)
    | tv_num u /= boundTyVarNo && (not respectBVs || u `notElem` bound_tyvars) = varBindWithEqs u t
    | otherwise                                                                = Nothing
mguWork respectBVs rejectSkolEqs bound_tyvars tf1@(TForall vs1 q1@(CQType ps1 _)) tf2@(TForall vs2 q2@(CQType ps2 _))
    -- The variables of a quantifier are named by position (mkTForall), so
    -- the usual case of two equal types needs no instantiation.
    | tf1 == tf2 = Just (nullSubst, [])
    | length vs1 == length vs2
    , map tv_kind vs1 == map tv_kind vs2
    , length ps1 == length ps2
    , map cpred_tc ps1 == map cpred_tc ps2 = do
        let avoidIds = S.unions [S.fromList (map getTyVarId bound_tyvars),
                                 allTyVarIds tf1, allTyVarIds tf2]
            skols = freshForallSkolems avoidIds (map tv_kind vs1)
            skolSet = S.fromList skols
            CQType ps1' b1' = replaceTyVarsCQ (zip vs1 (map TVar skols)) q1
            CQType ps2' b2' = replaceTyVarsCQ (zip vs2 (map TVar skols)) q2
            lhsTys = map expandSyn (b1' : concatMap cpred_args ps1')
            rhsTys = map expandSyn (b2' : concatMap cpred_args ps2')
            unifySeq _ [] [] = Just (nullSubst, [])
            unifySeq bnd (x:xs) (y:ys) = do
                (s1, eqs1) <- mguWork respectBVs rejectSkolEqs bnd x y
                let xs' = if isNullSubst s1 then xs else apSub s1 xs
                    ys' = if isNullSubst s1 then ys else apSub s1 ys
                (s2, eqs2) <- unifySeq bnd xs' ys'
                return (s2 @@ s1, fastNub (eqs1 ++ eqs2))
            unifySeq _ _ _ = Nothing
        (s, eqs) <- unifySeq (skols ++ bound_tyvars) lhsTys rhsTys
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
                        (not respectBVs || v `notElem` bound_tyvars)
            neverHolds eq@(l', r') = mentionsSkol eq && not (any canBind (tv l' ++ tv r'))
            tf1' = if isNullSubst s then tf1 else apSub s tf1
            tf2' = if isNullSubst s then tf2 else apSub s tf2
        if substEscaped || (rejectSkolEqs && hasSkolEqs) || any neverHolds eqs'
          then Nothing
          else Just (s, if hasSkolEqs then (tf1', tf2') : outerEqs else outerEqs)
mguWork _ _ _ (TCon tc1) (TCon tc2) | tc1==tc2 = Just (nullSubst, [])
mguWork _ _ _ _ _ = Nothing

atfUnify :: [TyVar] -> Type -> Type -> Maybe (Subst, [(Type, Type)])
atfUnify bound_tyvars t1 t2
    | t1 == t2 = Just (nullSubst, [])
-- prefer an equality constraint to unifying a bound type variable
-- or defining a variable in terms of itself
atfUnify bound_tyvars (TVar u) t
    | not (u `elem` (bound_tyvars ++ tv t)) = varBindWithEqs u t
atfUnify bound_tyvars t (TVar u)
    | not (u `elem` (bound_tyvars ++ tv t)) = varBindWithEqs u t
atfUnify bound_tyvars t1 t2 = Just (nullSubst, [(t1,t2)])

numUnify :: [TyVar] -> Type -> Type -> Maybe (Subst, [(Type, Type)])
numUnify bound_tyvars t1 t2
    | t1 == t2 = Just (nullSubst, [])
numUnify bound_tyvars (TCon (TyNum n1 _)) (TCon (TyNum n2 _))
    | n1 /= n2 = Nothing
numUnify bound_tyvars tu@(TVar u) tv@(TVar v) =
    case (varUnify bound_tyvars u v tu tv) of
      Nothing -> Just (nullSubst, [(tu,tv)])
      res@(Just _) -> res
-- if the type we're unifying against has no type variables
-- (e.g. a number) then just do the substitution
-- should not be necessary because of bound variable handling in ctxreduce
-- numUnify bound_tyvars (TVar u) t | null (tv t) = varBind u t
-- numUnify bound_tyvars t (TVar u) | null (tv t) = varBind u t
-- prefer an equality constraint to unifying a bound type variable
-- or defining a variable in terms of itself
numUnify bound_tyvars (TVar u) t
    | not (u `elem` (bound_tyvars ++ tv t)) = varBindWithEqs u t
numUnify bound_tyvars t (TVar u)
    | not (u `elem` (bound_tyvars ++ tv t)) = varBindWithEqs u t
numUnify bound_tyvars t1 t2 = Just (nullSubst, [(t1,t2)])

varUnify :: [TyVar] -> TyVar -> TyVar -> Type -> Type -> Maybe (Subst, [(Type, Type)])
varUnify bound_tyvars u v tu tv
    | u == v = Just (nullSubst, [])
    | uFixed && vFixed = Nothing
    | uFixed = varBindWithEqs v tu
    | vFixed = varBindWithEqs u tv
  where
    uFixed = tv_num u == boundTyVarNo || u `elem` bound_tyvars
    vFixed = tv_num v == boundTyVarNo || v `elem` bound_tyvars
varUnify bound_tyvars u@(TyVar _ nu _) v@(TyVar _ nv _) tu tv
    | (isGeneratedTVar u) && (isGeneratedTVar v) =
        case (compare nu nv) of
          GT -> varBindWithEqs u tv
          LT -> varBindWithEqs v tu
          EQ -> internalError("don't substitute a variable for itself")
-- varUnify fall-throughs for ctxreduce
    | isGeneratedTVar u = varBindWithEqs u tv
    | isGeneratedTVar v = varBindWithEqs v tu
varUnify bound_tyvars u v tu tv = varBindWithEqs u tv
    {- traces ("varUnify fall-through (no generated): " ++
            ppReadable (bound_tyvars, u, tv)) $ varBind u tv -}

instance (Types t, Unify t) => Unify [t] where
    mgu bound_tyvars (x:xs) (y:ys) = do
        (s1,eqs1) <- mgu bound_tyvars x y
        (s2,eqs2) <- mgu bound_tyvars (apSub s1 xs) (apSub s1 ys)
        return (s2 @@ s1, fastNub (eqs1 ++ eqs2))
    mgu bound_tyvars []     []     = return (nullSubst, [])
    mgu bound_tyvars _      _      = Nothing
    mguModal bound_tyvars (x:xs) (y:ys) = do
        (s1,eqs1) <- mguModal bound_tyvars x y
        (s2,eqs2) <- mguModal bound_tyvars (apSub s1 xs) (apSub s1 ys)
        return (s2 @@ s1, fastNub (eqs1 ++ eqs2))
    mguModal bound_tyvars []     []     = return (nullSubst, [])
    mguModal bound_tyvars _      _      = Nothing
    mguPending bound_tyvars (x:xs) (y:ys) = do
        (s1,eqs1) <- mguPending bound_tyvars x y
        (s2,eqs2) <- mguPending bound_tyvars (apSub s1 xs) (apSub s1 ys)
        return (s2 @@ s1, fastNub (eqs1 ++ eqs2))
    mguPending _            []     []     = return (nullSubst, [])
    mguPending _            _      _      = Nothing

varBindWithEqs :: TyVar -> Type -> Maybe (Subst, [(Type, Type)])
varBindWithEqs u t = fmap no_eqs $ varBind u t
 where no_eqs s = (s,[])

varBind :: TyVar -> Type -> Maybe Subst
varBind u t | t == TVar u      = Just nullSubst
            | isUnSatSyn t               = Nothing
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
