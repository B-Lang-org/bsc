{-# LANGUAGE PatternGuards #-}
module ISyntaxCheck(iGetKind,
                    tCheckIPackage,
                    tCheckIModule) where

import qualified Data.List as List
import qualified Data.Map as M
import qualified Data.Set as S
import qualified EquivalenceClass as EC

import ErrorUtil(internalError)
import Flags(Flags)
import PPrint hiding(empty)
import Position
import Id
import PreIds
import ISyntax
import ISyntaxSubst(tSubst)
import ISyntaxUtil
import Changed(changedOrId)
import IExpandUtils
import SymTab(SymTab, mustFindClass, findSClass)

import Pred
import CType
import TCMisc
import TIMonad

import IOUtil(progArgs)
import Util(tracep, fromJustOrErr)

doTraceICheck :: Bool
doTraceICheck = "-trace-icheck" `elem` progArgs

trace_icheck :: String -> a -> a
trace_icheck = tracep doTraceICheck

-----

hasITForAll :: IType -> Bool
hasITForAll (ITForAll {}) = True
hasITForAll (ITAp f a)    = hasITForAll f || hasITForAll a
hasITForAll _             = False

freshISkolem :: S.Set Id -> Id
freshISkolem avoid = go (0 :: Int)
  where
    go n =
        let cand = enumId "isk#" noPosition n
        in  if S.member cand avoid then go (n + 1) else cand

eqForAll :: (Env -> IType -> IType -> Bool) -> Env
         -> Id -> IKind -> IType -> Id -> IKind -> IType -> Bool
eqForAll cont r@(E _ _ used _ _) i k t i' k' t'
    | k /= k' = False
    | i == i' && not (S.member i used) =
        cont (addK i k r) t t'
    | otherwise =
        let avoid = S.insert i (S.insert i' (used `S.union` aTVars t `S.union` aTVars t'))
            sk = freshISkolem avoid
            vSk = ITVar sk
        in  cont (addK sk k r) (tSubst i vSk t) (tSubst i' vSk t')

eqType :: Flags -> SymTab -> IATFCache -> Env -> IType -> IType -> Bool
eqType flags symt cache r (ITForAll i k t) (ITForAll i' k' t') =
    eqForAll (eqType flags symt cache) r i k t i' k' t'
eqType flags symt cache r t t' = eqType0 flags symt cache r t t'

-- Syntactic equality.  Unlike (==) on IType, it compares binder kinds.
eqTypeSyn :: IType -> IType -> Bool
eqTypeSyn (ITForAll i k t) (ITForAll i' k' t') =
    i == i' && k == k' && eqTypeSyn t t'
eqTypeSyn (ITAp f a) (ITAp f' a') = eqTypeSyn f f' && eqTypeSyn a a'
eqTypeSyn (ITVar i) (ITVar i') = i == i'
eqTypeSyn (ITCon i _ _) (ITCon i' _ _) = i == i'
eqTypeSyn (ITNum n) (ITNum n') = n == n'
eqTypeSyn (ITStr s) (ITStr s') = s == s'
eqTypeSyn _ _ = False

eqType0 :: Flags -> SymTab -> IATFCache -> Env -> IType -> IType -> Bool
eqType0 flags symt cache r@(E _ _ _ eqs _) t t' =
    let -- identical types are the usual case
        r_syn = eqTypeSyn t t'
        r_eq1 = eqType1 flags symt cache r t t'
        r_ec = not r_eq1 && EC.isEqual eqs (TKey t) (TKey t')
        noForAll = not (hasITForAll t) && not (hasITForAll t')
        r_num = not r_eq1 && not r_ec && noForAll && eqTypeNum flags symt r t t'
        result = r_syn || r_eq1 || r_ec || r_num
    in trace_icheck ("eqType0: " ++ ppReadable t ++ " =?= " ++ ppReadable t'
                     ++ " eq1=" ++ show r_eq1
                     ++ " ec=" ++ show r_ec
                     ++ " result=" ++ show result) $
       result

eqType1 :: Flags -> SymTab -> IATFCache -> Env -> IType -> IType -> Bool

-- hack to make commutative type constructors work
eqType1 flags symt cache r (ITAp (ITAp (ITAp (ITCon i _ _) t1) t2) t3)
                           (ITAp (ITAp (ITAp (ITCon i' _ _) t1') t2') t3')
    | (i == i') && (hasIdProp i IdPCommutativeTCon) =
    eqType0 flags symt cache r t3 t3' &&
    (((eqType0 flags symt cache r t1 t1') && (eqType0 flags symt cache r t2 t2')) ||
     ((eqType0 flags symt cache r t1 t2') && (eqType0 flags symt cache r t2 t1')))

-- look for arrows and add any dictionaries
eqType1 flags symt cache r (ITAp (ITAp (ITCon tc _ _) tA) tB)
                           (ITAp (ITAp (ITCon tc' _ _) tA') tB')
    | (tc == idArrow noPosition) && (tc' == idArrow noPosition) =
    trace_icheck ("eqType1 arrow: adding dict from " ++ ppReadable tA) $
    let r2 = addDict flags symt cache tA r
    in  eqType0 flags symt cache r tA tA' && eqType0 flags symt cache r2 tB tB'

eqType1 flags symt cache r (ITForAll i k t) (ITForAll i' k' t') =
    eqForAll (eqType0 flags symt cache) r i k t i' k' t'
eqType1 flags symt cache r (ITAp f a) (ITAp f' a') =
    eqType0 flags symt cache r f f' && eqType0 flags symt cache r a a'
eqType1 _ _ _ _ (ITVar i) (ITVar i') = i == i'
eqType1 _ _ _ _ (ITCon i _ _) (ITCon i' _ _) = i == i'
eqType1 _ _ _ _ (ITNum n) (ITNum n') = n == n'
eqType1 _ _ _ _ (ITStr s) (ITStr s') = s == s'
eqType1 _ _ _ _ _ _ = False

-- Decide if two (numeric) types are equal by creating a NumEq proviso
-- in CSyntax and applying "satisfy".  In addition to the explicit
-- preds from the env's PredEnv, we inject the env's numeric-kind EC
-- equivalences as NumEq preds.  Without that, predicates implied by
-- the env --- e.g. `Bits (a, b) sab <= (Bits a sa, Bits b sb, Add sa
-- sb sab)` decomposes the parent's `SizeOf (a, b) ≡ sab` link into
-- only the three sub-preds; fundep-derived sub-goals like `NumEq sa
-- sa'` (when the env has two `Bits a _` dicts with different result
-- vars) cannot be discharged even though the EC records `sa ≡ sa'`.
eqTypeNum :: Flags -> SymTab -> Env -> IType -> IType -> Bool
eqTypeNum flags symt r@(E _ _ _ ecRaw _) t1 t2
    -- Attempt to save time by weeding out cases without TAdd, SizeOf, etc
    -- (since there's no use trying to equate "n" and "m", for instance)
    -- The kinds must agree but need not be numeric: the solver also proves
    -- equalities of associated types that the dictionaries in scope do not
    -- state directly.
    | (isITAp t1 || isITAp t2)
    , Just k <- kCheck r t1
    , kCheck r t2 == Just k
    , Just (r', t1') <- convType r t1
    , Just (rWithT2@(E _ _ _ _ (PredEnv _ m s)), t2') <- convType r' t2 =
    let numEqCls = mustFindClass symt (CTypeclass idNumEq)
        boundTVs = M.elems m
        -- For each numeric-kind EC class, emit a spanning tree of
        -- equalities (n-1 pairs, not all n*(n-1)/2) --- satisfy chases
        -- transitively via unification, so this is enough.
        -- Convert each numeric-kind EC class first, then emit spanning pairs
        -- across the convertible members so an unconvertible member cannot
        -- disconnect the class.
        convClassMembers env [] = (env, [])
        convClassMembers env (x : xs)
            | kCheck r x == Just IKNum
            , Just (env1, tx) <- convType env x =
                let (env2, txs) = convClassMembers env1 xs
                in  (env2, tx : txs)
            | otherwise = convClassMembers env xs
        convAllClasses env [] = (env, [])
        convAllClasses env (cls : clss) =
            let (env1, tcls) = convClassMembers env cls
                pairs = case tcls of
                          (t0 : rest) -> [(t0, ty) | ty <- rest]
                          []          -> []
                (env2, restPairs) = convAllClasses env1 clss
            in  (env2, pairs ++ restPairs)
        (_, ecNumEqTypes) = convAllClasses rWithT2 (map (map unTKey) (EC.classes ecRaw))
        satisfyEq = do
          eqs <- mapM mkEPred (S.toList s)
          ecEqs <- mapM (\(a, b) -> mkEPred (IsIn numEqCls [a, b]))
                        ecNumEqTypes
          addBoundTVs boundTVs
          addExplPreds (eqs ++ ecEqs)
          vp <- mkVPredFromPred [] (IsIn numEqCls [t1', t2'])
          satisfyFV boundTVs (eqs ++ ecEqs) [vp]
        ti_result = tiResult (runTI flags False symt satisfyEq)
        result = case ti_result of
                   Right ([],_) -> True
                   _ -> False
    in  trace_icheck ("eqTypeNum: " ++ ppReadable t1 ++ " =?= " ++ ppReadable t2
                      ++ " preds=" ++ ppReadable (S.toList s)
                      ++ " result=" ++ show result
                      ++ (case ti_result of
                            Left msgs -> " err=" ++ show msgs
                            Right (vps, _) -> " remaining=" ++ ppReadable vps)) $
        result
 where isITAp (ITAp _ _) = True
       isITAp _          = False
eqTypeNum _ _ _ _ _ = False

-------

assert :: (PPrint e, Show t) => Bool -> String -> e -> t -> a -> a
assert True  s e t x = x
assert False s e t x = internalError ("assert failed: " ++ s ++ "\n" ++ ppReadable e ++ "\n" ++ (show t))
--assert False s e x = internalError ("assert failed: " ++ s ++ "\n" ++ ppDebug e)

type EqTy = Env -> IType -> IType -> Bool

tCheck :: Flags -> SymTab -> IATFCache -> Env -> EqTy -> IExpr a -> IType
tCheck flags symt cache r eqTy ec@(ILam i t e) =
    -- assert (kCheckErr r t == IKStar) "ILam" (ec, kCheckErr r t) $
        trace_icheck ("tCheck ILam: " ++ ppReadable i ++ " :: " ++ ppReadable t) $
        itFun t (tCheck flags symt cache (addT flags symt cache i t r) eqTy e)
tCheck flags symt cache r eqTy ec@(IAps f0 ts [a]) =
        let f = iAps f0 ts []
            norm = changedOrId $ fullTypeNormalizer flags symt cache
            at = norm $ tCheck flags symt cache r eqTy a
            (rt, at') =
                case norm $ tCheck flags symt cache r eqTy f of
                    ITAp (ITAp arr at') rt | arr == itArrow -> (rt, at')
                    tt -> internalError ("tCheck IAp: " ++ ppReadable(ec, f, tt))
            eq_result = eqTy r at at'
        in  trace_icheck ("tCheck IAps: at=" ++ ppReadable at
                          ++ " at'=" ++ ppReadable at'
                          ++ " eq=" ++ show eq_result) $
            assert eq_result "IAp"
               (r, ec, a, (at, at') {-, (f,ft),(a,at)-}) (at, at') rt
tCheck flags symt cache r eqTy (IAps f ts (e:es)) =
    tCheck flags symt cache r eqTy (IAps (IAps f ts [e]) [] es)
tCheck _ _ _ r _ (IVar i) = findT i r
tCheck flags symt cache r eqTy (ILAM i k e) =
    ITForAll i k (tCheck flags symt cache (addK i k r) eqTy e)
tCheck flags symt cache r eqTy ec@(IAps e [t] []) =
        case tCheck flags symt cache r eqTy e of
        ITForAll i k rt ->
            let kt = kCheckErr r t
                rt'= tSubst i t rt
            in  trace_icheck ("tCheck IAP: t=" ++ ppReadable t
                              ++ " k=" ++ ppReadable k ++ " kt=" ++ ppReadable kt) $
                assert (k == kt) "IAP" (ec, (i,k,rt), kt) (k, kt) rt'
        tt -> internalError ("tCheck IAP: " ++ ppReadable (ec, tt))
tCheck flags symt cache r eqTy (IAps f (t:ts) []) =
    tCheck flags symt cache r eqTy (IAps (IAps f [t] []) ts [])
tCheck _ _ _ _ _ (ICon c ic) = iConType ic
tCheck flags symt cache r eqTy (IAps f [] []) =
    trace_icheck ("tCheck IAps []: " ++ show f) $
    tCheck flags symt cache r eqTy f
tCheck _ _ _ _ _ (IRefT t _ _ _) = t
--tCheck _ _ _ _ e = internalError ("no match in tCheck: " ++ ppReadable e)

kCheck :: Env -> IType -> Maybe IKind
kCheck r (ITForAll i k t) = kCheck (addK i k r) t
kCheck r tc@(ITAp f a) = do
  kf <- kCheck r f
  case kf of
    IKFun ka kr ->
        do ka' <- kCheck r a
           assert (ka' == ka) "ITAp" (tc, (f, kf), (ka', ka)) (ka', ka) $ return kr
    k -> internalError ("kCheck " ++ ppReadable (tc, k))
kCheck r (ITVar i) = findK i r
kCheck r (ITCon _ k _) = return k
kCheck r (ITNum _) = return IKNum
kCheck r (ITStr _) = return IKStr

iGetKind :: IType -> Maybe IKind
iGetKind = kCheck emptyEnv

kCheckErr :: Env -> IType -> IKind
kCheckErr r t = fj $ kCheck r t
  where fj = fromJustOrErr ("findK: " ++ ppReadable (r, t))

tCheckIPackage :: Flags -> SymTab -> IPackage a -> Bool
tCheckIPackage flags symt (IPackage pi _ _ ds atf_cache) =
    let r  = emptyEnv
        eqTy = eqType flags symt atf_cache
        defOK (IDef i t e _) =
            trace_icheck ("=== tCheckIPackage defOK: " ++ ppReadable i ++ " :: " ++ ppReadable t) $
            let t' = tCheck flags symt atf_cache r eqTy e
            in  assert (eqTy r t' t) "defOK1"
                    (i,e,(t,t')) (t, t') True
    in  all defOK ds

tCheckIModule :: Flags -> SymTab -> IModule a -> Bool
tCheckIModule flags symt (IModule { imod_type_args  = iks,
                                    imod_local_defs = ds,
                                    imod_rules      = rs,
                                    imod_interface  = ifc }) =
        let eqTy _ = (==) -- Just direct equality, no other manipulations.
            r = foldr (\ (i, k) r -> addK i k r) emptyEnv iks
            defOK (IDef i t e _) =
                let t' = tCheck flags symt M.empty r eqTy e
                in  assert (t == t') "defOK2"
                        (i,e,(t,t')) (t, t') True
            ifcOK (IEFace i _ maybe_e maybe_r _ _) =
                       (case maybe_e of
                          Just (e,t) -> defOK (IDef i t e [])
                          _ -> True)
                       &&
                       (case maybe_r of
                          Just rs -> rulesOK rs
                          _ -> True)

            rulesOK (IRules sps rs) = all ruleOK rs
            ruleOK (IRule { irule_pred = p , irule_body = a }) =
                let tp = tCheck flags symt M.empty r eqTy p
                    ta = tCheck flags symt M.empty r eqTy a
                in
                    assert (tp == itBit1) "ruleOK p"
                        (p, tp) (p, tp) True &&
                    assert (ta == itAction) "ruleOK a"
                        (a, ta) (p, tp) True
        in  all defOK ds && rulesOK rs && all ifcOK ifc

-------

-- An IType as a key of the equivalence classes.  Unlike the ordering of
-- IType, the ordering of the key includes binder kinds.
newtype TKey = TKey IType

unTKey :: TKey -> IType
unTKey (TKey t) = t

instance Eq TKey where
    a == b = compare a b == EQ

instance Ord TKey where
    compare (TKey a) (TKey b) =
        case compare a b of
          EQ -> compare (binderKinds a []) (binderKinds b [])
          o  -> o

binderKinds :: IType -> [IKind] -> [IKind]
binderKinds (ITForAll _ k t) ks = k : binderKinds t ks
binderKinds (ITAp f a) ks = binderKinds f (binderKinds a ks)
binderKinds _ ks = ks

data Env = E (M.Map Id IType) (M.Map Id IKind) (S.Set Id) (EC.EquivClasses TKey) PredEnv

emptyEnv :: Env
emptyEnv = E M.empty M.empty S.empty EC.empty emptyPredEnv

addDict :: Flags -> SymTab -> IATFCache -> IType -> Env -> Env
addDict flags symt cache t e@(E tm km used eqs _) =
    trace_icheck ("addDict: " ++ ppReadable t ++ " -> eqs: " ++ ppReadable raw_eqs) $
    E tm km used' eqs' ps'
  where norm = changedOrId $ fullTypeNormalizer flags symt cache
        expandNormPairs (x, y) =
            let x' = norm x
                y' = norm y
            in  (x, y)
                : [ (x, x') | x' /= x ]
               ++ [ (y, y') | y' /= y ]
        raw_eqs = case t of
                    (ITAp (ITAp (ITCon i _ _) t1) t2)
                         | i == idLog   -> [(ITAp iTLog t1, t2)]
                         | i == idNumEq -> [(t1, t2)]
                    (ITAp (ITAp (ITAp (ITCon i _ _) t1) t2) t3)
                         -- XXX should we also equate T#(t2,t1)
                         | i == idAdd -> [(ITAp (ITAp iTAdd t1) t2, t3)]
                         | i == idMax -> [(ITAp (ITAp iTMax t1) t2, t3)]
                         | i == idMin -> [(ITAp (ITAp iTMin t1) t2, t3)]
                         | i == idMul -> [(ITAp (ITAp iTMul t1) t2, t3)]
                         | i == idDiv -> [(ITAp (ITAp iTDiv t1) t2, t3)]
                    -- For classes with type functions: add ATF equivalences.
                    -- E.g., for Container f e with "type Elem f = e":
                    -- dict type "Container a Maybe" adds (Elem a, Maybe)
                    otherwise -> concatMap expandNormPairs (atfEqsFromDict symt t)
        eqs' = let eqFn (x,y) ec = EC.equate (TKey x) (TKey y) ec
               in  foldr eqFn eqs raw_eqs
        (ps', predAdded) = addPred symt e t
        eqVars = List.foldl' (\acc (x, y) -> acc `S.union` aTVars x `S.union` aTVars y)
                             used raw_eqs
        used' = if predAdded then eqVars `S.union` aTVars t else eqVars

-- Generate type function equivalences from a class dictionary type.
-- For a class with "type Elem f = e", when dict type "Container a Maybe"
-- is added, produce the equivalence (Elem a, Maybe).
atfEqsFromDict :: SymTab -> IType -> [(IType, IType)]
atfEqsFromDict symt dictType =
    let (hd, classArgs) = splitITAp dictType
        nthMaybe idx xs
            | idx < 0   = Nothing
            | otherwise = case drop idx xs of
                            (x : _) -> Just x
                            []      -> Nothing
        kToIK KStar = IKStar
        kToIK KNum  = IKNum
        kToIK KStr  = IKStr
        kToIK (Kfun a b) = IKFun (kToIK a) (kToIK b)
        kToIK (KVar _) = IKStar
    in case hd of
         ITCon cid _ _
           | Just cls <- findSClass symt (CTypeclass cid) ->
             [ (List.foldl' ITAp atfTyCon paramArgs, targetArg)
             | (TyCon atfId (Just atfK) ti, pIdxs, tIdx) <- assocTypes cls
             , Just targetArg <- [nthMaybe tIdx classArgs]
             , Just paramArgs <- [mapM (`nthMaybe` classArgs) pIdxs]
             , let atfTyCon = ITCon atfId (kToIK atfK) ti
             ]
         _ -> []

addT :: Flags -> SymTab -> IATFCache -> Id -> IType -> Env -> Env
addT flags symt cache i t (E tm km used eqs ps) =
    trace_icheck ("addT: " ++ ppReadable i ++ " :: " ++ ppReadable t) $
    addDict flags symt cache t $ E (M.insert i t tm) km used eqs ps

addK :: Id -> IKind -> Env -> Env
addK i k (E tm km used eqs ps) = E tm (M.insert i k km) (S.insert i used) eqs ps

findT :: Id -> Env -> IType
findT i (E tm _ _ _ _) =
    case M.lookup i tm of
        Just t -> t
        Nothing -> internalError ("ISyntaxCheck.findT " ++ ppString i ++ "\n" ++ ppReadable (M.toList tm))

findK :: Id -> Env -> Maybe IKind
findK i (E _ km _ _ _) = M.lookup i km

instance PPrint Env where
    pPrint d _ (E tm km _ eqs _) =
        text "Env" <+>
        (pPrint d 0 (M.toList tm) $$
         pPrint d 0 (M.toList km) $$
         pPrint d 0 (map (map unTKey) (EC.classes eqs)) $$
         text "PredEnv")

------

data PredEnv = PredEnv Int (M.Map Id TyVar) (S.Set Pred.Pred)

emptyPredEnv :: PredEnv
emptyPredEnv = PredEnv 0 M.empty S.empty

convType :: Env -> IType -> Maybe (Env, Type)
convType _ (ITForAll {}) = Nothing
convType r (ITAp t1 t2) = do
    (r', t1') <- convType r t1
    (r'', t2') <- convType r' t2
    return (r'', TAp t1' t2')
convType r@(E tm km used eqs (PredEnv n m s)) (ITVar i) =
    case (M.lookup i m) of
      Just tyvar -> Just (r, TVar tyvar)
      Nothing ->
          let k = fromJustOrErr ("findK: " ++ ppReadable (r, i)) $ findK i r
              tyvar = TyVar i n (iToCK k)
              r' = E tm km used eqs (PredEnv (n+1) (M.insert i tyvar m) s)
          in  Just (r', TVar tyvar)
convType r (ITCon i k s) = Just (r, TCon (TyCon i (Just (iToCK k)) s))
convType r (ITNum n) = Just (r, TCon (TyNum n noPosition))
convType r (ITStr s) = Just (r, TCon (TyStr s noPosition))

convTypes :: Env -> [IType] -> Maybe (Env, [Type])
convTypes r [] = Just (r, [])
convTypes r (t:ts) = do
    (r', t') <- convType r t
    (r'', ts') <- convTypes r' ts
    return (r'', t':ts')

addPred :: SymTab -> Env -> IType -> (PredEnv, Bool)
addPred symt r@(E _ _ _ _ ps) t =
    let
        res =
            case (splitITAp t) of
              (ITCon i _ _, as) | (Just cls) <- findSClass symt (CTypeclass i)
                -> do (r', as') <- convTypes r as
                      return (r', IsIn cls as')
              _ -> Nothing
    in
        case res of
          Just (E _ _ _ _ (PredEnv n m s), new_pred) ->
              (PredEnv n m (S.insert new_pred s), True)
          Nothing -> (ps, False)

------
