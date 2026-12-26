{-# LANGUAGE PatternGuards #-}
module ISyntaxCheck(iGetKind,
                    tCheckIPackage,
                    tCheckIModule) where

import qualified Data.List as List
import qualified Data.Map as M
import qualified Data.Set as S
import qualified EquivalenceClass as EC

import ErrorUtil(internalError)
import Flags(Flags, allowIncoherentMatches)
import PPrint hiding(empty)
import Position
import Id
import PreIds
import ISyntax
import ISyntaxSubst(tSubst, tSubstBatch, etSubst)
import ISyntaxUtil
import Changed(changedOrId)
import IExpandUtils
import SymTab(SymTab, mustFindClass, findSClass)
import StdPrel(clsTypeEq)

import Pred
import CType
import TCMisc
import TIMonad
import IConv(PreFDMap, isClassDictIType, isTypeEqIType, hasITForAll, hasITAtf,
             mayTriggerCoherentFD, mayRefineIDict,
             insertPreFD, rebuildPreFDMap, maskPreFDs,
             occursProperISubterm, expandISuperDicts, atfEqsFromDict,
             rewriteIATFs, saturateITypeEqs)

import IOUtil(progArgs)
import Util(tracep, fromJustOrErr)

doTraceICheck :: Bool
doTraceICheck = "-trace-icheck" `elem` progArgs

trace_icheck :: String -> a -> a
trace_icheck = tracep doTraceICheck

-----

freshISkolem :: S.Set Id -> Id
freshISkolem avoid = go (0 :: Int)
  where
    go !n =
        let cand = enumId "isk#" noPosition n
        in  if S.member cand avoid then go (n + 1) else cand

eqForAll :: (Env -> IType -> IType -> Bool) -> Env
         -> Id -> IKind -> IType -> Id -> IKind -> IType -> Bool
eqForAll cont r@(E _ _ used _ _ _ _ _ _ _ _ _) i k t i' k' t'
    | k /= k' = False
    | i == i' && not (S.member i used) =
        cont (addK i k r) t t'
    | otherwise =
        let avoid = S.insert i (S.insert i' (used `S.union` aTVars t `S.union` aTVars t'))
            sk = freshISkolem avoid
            vSk = ITVar sk
            t1 = if i  == sk then t  else tSubst i  vSk t
            t2 = if i' == sk then t' else tSubst i' vSk t'
        in  cont (addK sk k r) t1 t2

eqType :: Flags -> SymTab -> IATFCache -> Env -> IType -> IType -> Bool
eqType flags symt cache r t0 t0'
    | t0 == t0' && not (hasITForAll t0) = True
    | otherwise =
        case (applyEnvEqSubst flags symt cache r t0, applyEnvEqSubst flags symt cache r t0') of
          (ITForAll i k t, ITForAll i' k' t') ->
              eqForAll (eqType flags symt cache) r i k t i' k' t'
          (t, t') -> eqTypeNorm flags symt cache r t t'

eqType0 :: Flags -> SymTab -> IATFCache -> Env -> IType -> IType -> Bool
eqType0 flags symt cache r t0 t0'
    | t0 == t0' && not (hasITForAll t0) = True
    | otherwise =
        let t  = applyEnvEqSubst flags symt cache r t0
            t' = applyEnvEqSubst flags symt cache r t0'
        in  eqTypeNorm flags symt cache r t t'

eqTypeNorm :: Flags -> SymTab -> IATFCache -> Env -> IType -> IType -> Bool
eqTypeNorm flags symt cache r@(E _ _ _ eqs _ _ _ _ _ _ _ _) t t'
    | t == t' && not (hasITForAll t) = True
    | otherwise =
        let r_eq1 = eqType1 flags symt cache r t t'
            noForAll = not r_eq1 && not (hasITForAll t) && not (hasITForAll t')
            r_ec = noForAll && EC.isEqual eqs t t'
            r_num = noForAll && not r_ec && eqTypeNum flags symt r t t'
            result = r_eq1 || r_ec || r_num
        in trace_icheck ("eqType0: " ++ ppReadable t ++ " =?= " ++ ppReadable t'
                         ++ " eq1=" ++ show r_eq1
                         ++ " ec=" ++ show r_ec
                         ++ " result=" ++ show result) $
           result

eqType1 :: Flags -> SymTab -> IATFCache -> Env -> IType -> IType -> Bool

-- hack to make commutative type constructors work
eqType1 flags symt cache r (ITAp (ITAp (ITCon i _ _) t1) t2)
                           (ITAp (ITAp (ITCon i' _ _) t1') t2')
    | (i == i') && (hasIdProp i IdPCommutativeTCon) =
    ((eqType0 flags symt cache r t1 t1') && (eqType0 flags symt cache r t2 t2')) ||
    ((eqType0 flags symt cache r t1 t2') && (eqType0 flags symt cache r t2 t1'))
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
eqTypeNum flags symt r@(E _ _ _ ecRaw _ _ _ _ _ _ _ _) t1 t2
    -- Attempt to save time by weeding out cases without TAdd, SizeOf, ATFs, etc
    -- (since there's no use trying to equate "n" and "m", for instance)
    | (isITAp t1 || isITAp t2)
    , Just k <- kCheck r t1
    , kCheck r t2 == Just k
    , Just (r', t1') <- convType r t1
    , Just (rWithT2@(E _ _ _ _ (PredEnv m s psOrdered) _ _ _ _ _ _ _), t2') <- convType r' t2 =
    let numEqCls = mustFindClass symt (CTypeclass idNumEq)
        eqClsFor ik
            | ik == IKNum = numEqCls
            | otherwise   = clsTypeEq symt (iToCK ik)
        boundTVs = M.elems m
        -- For each EC class of a convertible kind, emit a spanning tree of
        -- equalities (n-1 pairs, not all n*(n-1)/2) --- satisfy chases
        -- transitively via unification and enterEqScope, so this is enough.
        -- Convert each EC class first, then emit spanning pairs across the
        -- convertible members so an unconvertible member cannot disconnect
        -- the class.
        convClassMembers _   env [] = (env, [])
        convClassMembers cik env (x : xs)
            | kCheck r x == Just cik
            , Just (env1, tx) <- convType env x =
                let (env2, txs) = convClassMembers cik env1 xs
                in  (env2, tx : txs)
            | otherwise = convClassMembers cik env xs
        convAllClasses env [] = (env, [])
        convAllClasses env (cls : clss) =
            case [ (cik, cls) | x <- take 1 cls, Just cik <- [kCheck r x] ] of
              [(cik, _)] ->
                let (env1, tcls) = convClassMembers cik env cls
                    pairs = case tcls of
                              (t0 : rest) -> [(cik, t0, ty) | ty <- rest]
                              []          -> []
                    (env2, restPairs) = convAllClasses env1 clss
                in  (env2, pairs ++ restPairs)
              _ -> convAllClasses env clss
        (_, ecEqTriples) = convAllClasses rWithT2 (EC.classes ecRaw)
        satisfyEq = do
          eqs <- mapM mkEPred psOrdered
          ecEqs <- mapM (\(cik, a, b) -> mkEPred (IsIn (eqClsFor cik) [a, b]))
                        ecEqTriples
          addBoundTVs boundTVs
          addExplPreds (eqs ++ ecEqs)
          enterEqScope noPosition
          t1'' <- normT t1'
          t2'' <- normT t2'
          solvingEqs <- getExplPredsForTIExpl
          vp <- mkVPredFromPred [] (IsIn (eqClsFor k) [t1'', t2''])
          satisfyFV boundTVs solvingEqs [vp]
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
            norm = applyEnvEqSubst flags symt cache r
                 . changedOrId (fullTypeNormalizer flags symt cache)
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
tCheck flags symt cache r@(E _ _ used _ _ _ _ _ _ _ _ _) eqTy (ILAM i k e)
    | S.member i used =
        let sk = freshISkolem (S.insert i (used `S.union` aVars e))
            e' = if sk == i then e else etSubst i (ITVar sk) e
        in  ITForAll sk k (tCheck flags symt cache (addK sk k r) eqTy e')
    | otherwise =
        ITForAll i k (tCheck flags symt cache (addK i k r) eqTy e)
tCheck flags symt cache r eqTy ec@(IAps e [t] []) =
        case applyEnvEqSubst flags symt cache r (tCheck flags symt cache r eqTy e) of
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
kCheck (E _ km0 _ _ _ _ _ _ _ _ _ _) = go km0
  where
    go km (ITForAll i k t) = go (M.insert i k km) t
    go km tc@(ITAp f a) = do
      kf <- go km f
      case kf of
        IKFun ka kr ->
            do ka' <- go km a
               assert (ka' == ka) "ITAp" (tc, (f, kf), (ka', ka)) (ka', ka) $ return kr
        k -> internalError ("kCheck " ++ ppReadable (tc, k))
    go km (ITVar i) = M.lookup i km
    go _  (ITCon _ k _) = return k
    go _  (ITNum _) = return IKNum
    go _  (ITStr _) = return IKStr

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

data Env = E (M.Map Id IType)
             (M.Map Id IKind)
             (S.Set Id)
             (EC.EquivClasses IType)
             PredEnv
             (M.Map Id IType)
             (M.Map IType IType)
             !Bool
             !Bool
             [IType]
             !(S.Set IType)
             !PreFDMap

emptyEnv :: Env
emptyEnv = E M.empty M.empty S.empty EC.empty emptyPredEnv M.empty M.empty False False [] S.empty M.empty

applyEnvEqSubst :: Flags -> SymTab -> IATFCache -> Env -> IType -> IType
applyEnvEqSubst flags symt cache (E _ _ _ _ _ eqMap opMap _ _ _ _ _) t
    | M.null eqMap && M.null opMap = t
    | M.null opMap = changedOrId (fullTypeNormalizer flags symt cache) (tSubstBatch eqMap t)
    | otherwise =
        let normBase = changedOrId (fullTypeNormalizer flags symt cache)
            subEq x  = if M.null eqMap then x else tSubstBatch eqMap x
            t1 = normBase (subEq t)
            t2 = rewriteIATFs opMap t1
        in  if t2 == t1 then t1 else normBase (subEq t2)

rawDictEqs :: Bool -> (IType -> IType) -> SymTab -> IType -> [(IType, IType)]
rawDictEqs ai norm symt dt =
    let expandNormPairs (sound, x, y)
            -- Only insert ground-input ATF equations into symmetric equivalence
            -- classes; non-ground ATF projections stay one-way in opMap so two
            -- abstract dictionaries `D t x` and `D t y` never equate `x` and `y`.
            | not sound || not (S.null (fTVars x)) = []
            | otherwise =
                let x' = norm x
                    y' = norm y
                in  (x, y)
                    : [ (x, x') | x' /= x ]
                   ++ [ (y, y') | y' /= y ]
    in  case dt of
          ITAp (ITAp (ITCon i _ _) t1) t2
            | i == idLog   -> [(ITAp iTLog t1, t2)]
            | i == idNumEq -> [(t1, t2)]
          ITAp (ITAp (ITAp (ITCon i _ _) t1) t2) t3
            | i == idAdd -> [(ITAp (ITAp iTAdd t1) t2, t3)]
            | i == idMax -> [(ITAp (ITAp iTMax t1) t2, t3)]
            | i == idMin -> [(ITAp (ITAp iTMin t1) t2, t3)]
            | i == idMul -> [(ITAp (ITAp iTMul t1) t2, t3)]
            | i == idDiv -> [(ITAp (ITAp iTDiv t1) t2, t3)]
          _ -> concatMap expandNormPairs (atfEqsFromDict ai symt dt)

addDict :: Flags -> SymTab -> IATFCache -> IType -> Env -> Env
addDict flags symt cache t e@(E tm km used eqs ps0 eqMap opMap0 hasEq pendFD dicts dictSet preFDs)
    | not (isClassDictIType t) = e
    | S.member t dictSet       = e
    | otherwise =
        let (dictSet', freshSupers) = expandISuperDicts flags symt dictSet t
        in  if null freshSupers
            then e
            else
              let ai = allowIncoherentMatches flags
                  normBase = changedOrId $ fullTypeNormalizer flags symt cache
                  subEq eqm x = if M.null eqm then x else tSubstBatch eqm x
                  normIfAtf x = if hasITAtf x then normBase x else x
                  normLocal eqm opm x0
                      | M.null eqm && M.null opm = x0
                      | M.null opm               = subEq eqm x0
                      | M.null eqm               = rewriteIATFs opm x0
                      | otherwise =
                          let x1 = subEq eqm x0
                              x2 = rewriteIATFs opm x1
                          in  if x2 == x1 then x1 else subEq eqm x2
                  normMaps eqm opm x0 =
                      let x1 = normIfAtf (subEq eqm x0)
                          x2 = rewriteIATFs opm x1
                      in  if x2 == x1 then x1 else normIfAtf (subEq eqm x2)
                  revFresh = reverse freshSupers
                  dicts' = revFresh ++ dicts
                  hasAnyAtf = any (not . null . atfEqsFromDict ai symt) revFresh
                  prelimOp =
                      if not hasAnyAtf || hasEq || not (M.null eqMap)
                      then opMap0
                      else List.foldl'
                             (\curOp dSup ->
                                let normWithCur = normMaps eqMap curOp
                                in  List.foldl'
                                      (\mAcc (sound, lhs, rhs) ->
                                         if not sound || hasITForAll lhs || hasITForAll rhs
                                         then mAcc
                                         else let lhs' = case splitITAp lhs of
                                                           (atfCon, pArgs) ->
                                                             List.foldl' ITAp atfCon (map normWithCur pArgs)
                                                  rhs' = normWithCur rhs
                                              in  if lhs' == rhs' || occursProperISubterm lhs' rhs'
                                                  then mAcc
                                                  else M.insert lhs' rhs' mAcc)
                                      curOp
                                      (atfEqsFromDict ai symt dSup))
                             opMap0
                             revFresh
                  normLocalPrelim = normLocal eqMap prelimOp
                  normPrelim x =
                      let x1 = normLocalPrelim x
                      in  if hasITAtf x1 then normBase x1 else x1
                  (preFDs', hasNewPreFD) =
                      if hasAnyAtf && M.size prelimOp /= M.size opMap0
                      then rebuildPreFDMap ai symt normLocalPrelim dicts'
                      else List.foldl'
                             (\(mp, !ch) dSup ->
                                let (mp1, ch1) = insertPreFD ai symt normLocalPrelim dSup mp
                                in  (mp1, ch || ch1))
                             (preFDs, False)
                             revFresh
                  freshCoherentFD = any (mayTriggerCoherentFD ai symt . normLocalPrelim) revFresh
                  pendFD' = pendFD || freshCoherentFD
                  newHasEq =
                      hasEq ||
                      hasNewPreFD ||
                      any (mayRefineIDict ai symt normPrelim . normLocalPrelim) revFresh
              in  if not newHasEq && M.null eqMap
                  then
                    let stepNonEq (curUsed, curEqs, curPs, curOp) dSup =
                            let normWithCur = normBase . rewriteIATFs curOp
                                atfTriples = atfEqsFromDict ai symt dSup
                                nextOp =
                                    List.foldl'
                                      (\mAcc (sound, lhs, rhs) ->
                                         if not sound || hasITForAll lhs || hasITForAll rhs
                                         then mAcc
                                         else let lhs' = case splitITAp lhs of
                                                           (atfCon, pArgs) ->
                                                             List.foldl' ITAp atfCon (map normWithCur pArgs)
                                                  rhs' = normWithCur rhs
                                              in  if lhs' == rhs' || occursProperISubterm lhs' rhs'
                                                  then mAcc
                                                  else M.insert lhs' rhs' mAcc)
                                      curOp
                                      atfTriples
                                raw_eqs = rawDictEqs ai normBase symt dSup
                                new_eqs = [ (x, y) | (x, y) <- raw_eqs
                                                   , not (hasITForAll x)
                                                   , not (hasITForAll y) ]
                                nextEqs = foldr (\(x, y) ec -> EC.equate x y ec) curEqs new_eqs
                                (nextPs, _) =
                                    addPred symt (E tm km curUsed nextEqs curPs eqMap nextOp False pendFD' dicts' dictSet' preFDs') dSup
                                nextUsed = curUsed `S.union` aTVars dSup
                            in  (nextUsed, nextEqs, nextPs, nextOp)
                        (used', eqs', ps', opMap') =
                            List.foldl' stepNonEq (used, eqs, ps0, opMap0) revFresh
                    in  E tm km used' eqs' ps' eqMap opMap' False pendFD' dicts' dictSet' preFDs'
                  else if (hasEq || not (M.null eqMap)) &&
                          not hasAnyAtf &&
                          not hasNewPreFD &&
                          not freshCoherentFD &&
                          not pendFD &&
                          not (any isTypeEqIType revFresh)
                  then
                    let normCur = normMaps eqMap opMap0
                        stepSkipSat (curUsed, curEqs, curPs) dSup =
                            let dNorm = normCur dSup
                                raw_eqs = rawDictEqs ai normCur symt dNorm
                                new_eqs = [ (x, y) | (x, y) <- raw_eqs
                                                   , not (hasITForAll x)
                                                   , not (hasITForAll y) ]
                                nextEqs = foldr (\(x, y) ec -> EC.equate x y ec) curEqs new_eqs
                                (nextPs, _) =
                                    addPred symt (E tm km curUsed nextEqs curPs eqMap opMap0 True False dicts' dictSet' preFDs') dNorm
                                nextUsed = curUsed `S.union` aTVars dSup `S.union` aTVars dNorm
                            in  (nextUsed, nextEqs, nextPs)
                        (used', eqs', ps') =
                            List.foldl' stepSkipSat (used, eqs, ps0) revFresh
                    in  E tm km used' eqs' ps' eqMap opMap0 True False dicts' dictSet' preFDs'
                  else
                    let normFinal t0 =
                            let t1 = normBase (subEq finalEqm t0)
                                t2 = rewriteIATFs finalOpMap t1
                            in  if t2 == t1 then t1 else normBase (subEq finalEqm t2)
                        (finalEqm, finalOpEC, finalOpMap, finalNumPairs0) =
                            saturateITypeEqs flags symt normBase (Just (kCheck e)) km dicts' eqMap opMap0
                        normDicts = map normFinal dicts'
                        pendAfter =
                            pendFD' &&
                            any (mayTriggerCoherentFD ai symt) normDicts
                        (preFDsFinal, _) =
                            if finalEqm == eqMap && finalOpMap == prelimOp
                            then (preFDs', False)
                            else rebuildPreFDMap ai symt id normDicts
                        finalNumPairs = [ (normFinal l, normFinal r) | (l, r) <- reverse finalNumPairs0 ]
                        opaqueClassPairs =
                            [ (normFinal m0, normFinal m)
                            | (m0 : ms) <- EC.classes finalOpEC
                            , m <- ms ]
                        raw_eqs = concatMap (rawDictEqs ai normFinal symt) normDicts
                               ++ finalNumPairs
                               ++ [ (k, v) | (k, v) <- M.toList finalOpMap, S.null (fTVars k) ]
                               ++ opaqueClassPairs
                        new_eqs = [ (x, y) | (x, y) <- raw_eqs
                                           , not (hasITForAll x)
                                           , not (hasITForAll y) ]
                        eqs' = foldr (\(x, y) ec -> EC.equate x y ec) eqs new_eqs
                        itNumEqCon = ITCon idNumEq (IKFun IKNum (IKFun IKNum IKStar)) (TIstruct SClass [])
                        derivedNumDicts = [ ITAp (ITAp itNumEqCon l) r | (l, r) <- finalNumPairs ]
                        ps' = List.foldl'
                                (\curPs dt ->
                                   let (nextPs, _) = addPred symt (E tm km used eqs' curPs finalEqm finalOpMap True pendAfter dicts' dictSet' preFDsFinal) dt
                                   in  nextPs)
                                emptyPredEnv
                                (reverse (normDicts ++ derivedNumDicts))
                        freshVars = List.foldl' (\acc d -> acc `S.union` aTVars d) used revFresh
                        eqmVars = List.foldl' (\acc (kId, rhs) -> S.insert kId (acc `S.union` aTVars rhs))
                                              freshVars (M.toList finalEqm)
                        opVars  = List.foldl' (\acc (lhs, rhs) -> acc `S.union` aTVars lhs `S.union` aTVars rhs)
                                              eqmVars (M.toList finalOpMap)
                        eqVars = List.foldl' (\acc (x, y) -> acc `S.union` aTVars x `S.union` aTVars y)
                                             opVars new_eqs
                    in  trace_icheck ("addDict(TypeEq): " ++ ppReadable t
                                      ++ " -> eqSubst: " ++ ppReadable (M.toList finalEqm)
                                      ++ " -> eqs: " ++ ppReadable new_eqs) $
                        E tm km eqVars eqs' ps' finalEqm finalOpMap True pendAfter dicts' dictSet' preFDsFinal

addT :: Flags -> SymTab -> IATFCache -> Id -> IType -> Env -> Env
addT flags symt cache i t (E tm km used eqs ps eqMap opMap hasEq pendFD dicts dictSet preFDs) =
    trace_icheck ("addT: " ++ ppReadable i ++ " :: " ++ ppReadable t) $
    let used' = used `S.union` aTVars t
    in  addDict flags symt cache t $
        E (M.insert i t tm) km used' eqs ps eqMap opMap hasEq pendFD dicts dictSet preFDs

addK :: Id -> IKind -> Env -> Env
addK i k (E tm km used eqs ps eqMap opMap hasEq pendFD dicts dictSet preFDs)
    | not (S.member i used) =
        E tm (M.insert i k km) (S.insert i used) eqs ps eqMap opMap hasEq pendFD dicts dictSet preFDs
    | otherwise =
        let touches t = S.member i (aTVars t)
            anyDictTouches = any touches dicts
            eqMap'   = if M.null eqMap then eqMap
                       else M.filterWithKey (\u rhs -> u /= i && not (touches rhs)) eqMap
            opMap'   = if M.null opMap then opMap
                       else M.filterWithKey (\lhs rhs -> not (touches lhs) && not (touches rhs)) opMap
            dicts'   = if anyDictTouches then filter (not . touches) dicts else dicts
            dictSet' = if anyDictTouches then S.fromList dicts' else dictSet
            preFDs'  = if M.null preFDs then preFDs else maskPreFDs touches preFDs
            hasEq'   = (hasEq && not (null dicts')) || not (M.null eqMap')
            pendFD'  = pendFD && not (null dicts')
        in  E tm (M.insert i k km) (S.insert i used) eqs ps eqMap' opMap' hasEq' pendFD' dicts' dictSet' preFDs'

findT :: Id -> Env -> IType
findT i (E tm _ _ _ _ _ _ _ _ _ _ _) =
    case M.lookup i tm of
        Just t -> t
        Nothing -> internalError ("ISyntaxCheck.findT " ++ ppString i ++ "\n" ++ ppReadable (M.toList tm))

findK :: Id -> Env -> Maybe IKind
findK i (E _ km _ _ _ _ _ _ _ _ _ _) = M.lookup i km

instance PPrint Env where
    pPrint d _ (E tm km _ eqs _ eqMap opMap _ _ _ _ _) =
        text "Env" <+>
        (pPrint d 0 (M.toList tm) $$
         pPrint d 0 (M.toList km) $$
         pPrint d 0 (M.toList eqMap) $$
         pPrint d 0 (M.toList opMap) $$
         pPrint d 0 (EC.classes eqs) $$
         text "PredEnv")

------

data PredEnv = PredEnv (M.Map Id TyVar) (S.Set Pred.Pred) [Pred.Pred]

emptyPredEnv :: PredEnv
emptyPredEnv = PredEnv M.empty S.empty []

convType :: Env -> IType -> Maybe (Env, Type)
convType _ (ITForAll {}) = Nothing
convType r (ITAp t1 t2) = do
    (r', t1') <- convType r t1
    (r'', t2') <- convType r' t2
    return (r'', TAp t1' t2')
convType r@(E tm km used eqs (PredEnv m s psOrd) eqMap opMap hasEq pendFD dicts dictSet preFDs) (ITVar i) =
    case (M.lookup i m) of
      Just tyvar -> Just (r, TVar tyvar)
      Nothing ->
          let k = fromJustOrErr ("findK: " ++ ppReadable (r, i)) $ findK i r
              tyvar = TyVar i noTyVarNo (iToCK k)
              r' = E tm km used eqs (PredEnv (M.insert i tyvar m) s psOrd) eqMap opMap hasEq pendFD dicts dictSet preFDs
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
addPred symt r@(E _ _ _ _ ps _ _ _ _ _ _ _) t =
    let
        res =
            case (splitITAp t) of
              (ITCon i _ _, as)
                | not (isTypeEqDictId i)
                , Just cls <- findSClass symt (CTypeclass i)
                -> do (r', as') <- convTypes r as
                      return (r', IsIn cls as')
              _ -> Nothing
    in
        case res of
          Just (E _ _ _ _ (PredEnv m s psOrd) _ _ _ _ _ _ _, new_pred)
            | S.member new_pred s -> (PredEnv m s psOrd, False)
            | otherwise -> (PredEnv m (S.insert new_pred s) (new_pred : psOrd), True)
          Nothing -> (ps, False)

------
