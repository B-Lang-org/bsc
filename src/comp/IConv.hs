{-# LANGUAGE RankNTypes, ScopedTypeVariables, PatternGuards #-}
module IConv(
             iConvPackage, iConvT, iConvExpr, iConvSc, iConvDef,
             lookupSelType,
             PreFDMap,
             isClassDictIType, hasITForAll, hasITAtf, isInjectiveITCon, isTypeEqIType,
             isGroundInjectiveIType, mayTriggerCoherentFD, mayRefineIDict,
             insertPreFD, rebuildPreFDMap, maskPreFDs,
             occursProperISubterm,
             expandISuperDicts, atfEqsFromDict, rewriteIATFs, saturateITypeEqs,
             pairwiseIFDImprovements, coherentIInstImprovements
            ) where

import Data.List(union, findIndex)
import Data.Maybe(catMaybes)
import Data.Ord(comparing)
import qualified Data.Map as M
import qualified Data.Set as S
import qualified Data.List as List
import qualified EquivalenceClass as EC

import Util(fromJustOrErr, boolCompress)
import qualified SCC(tsort,Graph)
--import Util(findDup,traces)
--import Util(trace_answer)
import FStringCompat(getFString)
import PPrint(ppReadable, ppString)
import Error(internalError, ErrorHandle)
import Flags(Flags, allowIncoherentMatches)
import Position
import CSyntax
import CSyntaxTypes
import CFreeVars(getFVDl)
import Id
import PreStrings(fsTilde)
import PreIds
import StdPrel(clsTypeEq)

import Scheme
import Assump
import Pred
import SymTab
import Type(tPrimPair, tBit, HasKind(..))
import CType(cTVarKind, typeclassId, cTVarNum, getTyVarId, noTyVarNo)
import TypeOps(isPrimTFunName)
import StdPrel(isPreClass, mkNumInstBody)
import Subst(nullSubst)
import TIMonad(CATFCache, runTI, TIResult(..), addBoundTVs, addExplPreds,
               mkEPred, EPred(..), EqCanon, apEqSub, buildEqCanon, numEqCls)
import VModInfo(mkVModInfo, VName(..), VFieldInfo(..))
import Type(tString, fn, tName, tAttributes)
import TCMisc(expandSynN, soundFDRows, soundPreClassFDRows, isSoundATF,
              probeCoherentGivenImprovement)
import ISyntax
import ISyntaxSubst
import ISyntaxUtil
import Changed(Changed(..), changed2, changedOrId)
import Undefined
import Prim
import Pragma(CSchedulePragma, Pragma(..))
import IConvLet(docycles, reorderDs, unpoly)

-- import Debug.Trace

-- XXX consider creating an IConv state monad to store the various state
-- XXX that's passed around (read-only state like ErrorHandle, Flags, SymTab
-- XXX and possibly writeable state like the Env and scope variables)

type Env a = M.Map Id (IExpr a)

type PreFDMap = M.Map (Id, Int, [IType]) (S.Set [IType])

data CEnv a = CEnv {
    ce_vars     :: Env a,
    ce_kinds    :: M.Map Id IKind,
    _ce_varSub  :: M.Map Id IType,
    _ce_opaque  :: M.Map IType IType,
    _ce_hasEq   :: !Bool,
    _ce_pendFD  :: !Bool,
    _ce_dicts   :: [IType],
    _ce_dictSet :: !(S.Set IType),
    _ce_preFDs  :: !PreFDMap
}

mkCEnv :: Env a -> CEnv a
mkCEnv m = CEnv m M.empty M.empty M.empty False False [] S.empty M.empty

hasITForAll :: IType -> Bool
hasITForAll (ITForAll {}) = True
hasITForAll (ITAp f a)    = hasITForAll f || hasITForAll a
hasITForAll _             = False

isClassDictIType :: IType -> Bool
isClassDictIType dt =
    case splitITAp dt of
      (ITCon _ _ (TIstruct SClass _), _) -> True
      _ -> False

isInjectiveITCon :: IType -> Bool
isInjectiveITCon (ITNum _) = True
isInjectiveITCon (ITStr _) = True
isInjectiveITCon (ITCon _ _ (TItype {})) = False
isInjectiveITCon (ITCon _ _ (TIatf {})) = False
isInjectiveITCon (ITCon _ _ (TIstruct SClass _)) = False
isInjectiveITCon (ITCon i _ _)
    | isPrimTFunName i || i == idId = False
    | otherwise = True
isInjectiveITCon _ = False

isTypeEqIType :: IType -> Bool
isTypeEqIType dt =
    case splitITAp dt of
      (ITCon cid _ _, [_, _]) -> isTypeEqDictId cid
      _ -> False

hasITAtf :: IType -> Bool
hasITAtf (ITCon _ _ (TIatf {})) = True
hasITAtf (ITAp f a)             = hasITAtf f || hasITAtf a
hasITAtf (ITForAll _ _ b)       = hasITAtf b
hasITAtf _                      = False

isGroundInjectiveIType :: IType -> Bool
isGroundInjectiveIType (ITNum _)     = True
isGroundInjectiveIType (ITStr _)     = True
isGroundInjectiveIType (ITVar _)     = False
isGroundInjectiveIType (ITForAll {}) = False
isGroundInjectiveIType t@(ITCon {})  = isInjectiveITCon t
isGroundInjectiveIType t@(ITAp _ _)  =
    case splitITAp t of
      (hd, args) -> isInjectiveITCon hd && all isGroundInjectiveIType args

mayTriggerCoherentFD :: Bool -> SymTab -> IType -> Bool
mayTriggerCoherentFD ai symt dt =
    case splitITAp dt of
      (ITCon cid _ (TIstruct SClass _), args)
        | not (isTypeEqDictId cid)
        , not (any hasITForAll args)
        , Just cls <- findSClass symt (CTypeclass cid)
        , not (isPreClass cls)
        , length args == length (csig cls) ->
            any (\bs -> any (not . S.null . fTVars) (boolCompress bs args))
                (soundFDRows ai cls)
      _ -> False

mayRefineIDict :: Bool -> SymTab -> (IType -> IType) -> IType -> Bool
mayRefineIDict ai symt normFn dt =
    isTypeEqIType dt ||
    case splitITAp dt of
      (ITCon cid _ (TIstruct SClass _), args)
        | not (isTypeEqDictId cid)
        , not (any hasITForAll args)
        , Just cls <- findSClass symt (CTypeclass cid)
        , not (isPreClass cls)
        , length args == length (csig cls) ->
            let inpIsClosed x =
                    S.null (fTVars x) ||
                    (hasITAtf x && S.null (fTVars (normFn x)))
            in  any (\bs ->
                       let outs = boolCompress bs args
                           inps = boolCompress (map not bs) args
                       in  any (not . S.null . fTVars) outs &&
                           all inpIsClosed inps)
                    (soundFDRows ai cls)
      _ -> False

-- Expand a class dictionary type into any unseen dictionary types among itself
-- and its transitively implied superclasses, threading and returning the
-- accumulated dictionary set so duplicate `_tcdict` types short-circuit in
-- O(log |dictSet|).
expandISuperDicts :: Flags -> SymTab -> S.Set IType -> IType -> (S.Set IType, [IType])
expandISuperDicts flags symt initVis dt0
    | S.member dt0 initVis = (initVis, [])
    | otherwise =
        let (vis', revSupers) = go initVis [] dt0
        in  (vis', reverse revSupers)
  where
    go !vis acc dt
        | S.member dt vis = (vis, acc)
        | otherwise =
            let vis1 = S.insert dt vis
                acc1 = dt : acc
            in  case splitITAp dt of
                  (ITCon cid _ (TIstruct SClass _), args)
                    | not (isTypeEqDictId cid)
                    , Just cls <- findSClass symt (CTypeclass cid)
                    , length args == length (csig cls) ->
                      let vMap = M.fromList [ (getTyVarId v, a) | (v, a) <- zip (csig cls) args ]
                          mkSup (_, pSup) = tSubstBatch vMap (iConvT flags symt (predToType pSup))
                          sups = map mkSup (super cls)
                      in  List.foldl' (\(v, a) s -> go v a s) (vis1, acc1) sups
                  _ -> (vis1, acc1)

insertPreFD :: Bool -> SymTab -> (IType -> IType) -> IType -> PreFDMap -> (PreFDMap, Bool)
insertPreFD ai symt normFn dt mp0
    | isTypeEqIType dt = (mp0, False)
    | otherwise =
        case splitITAp dt of
          (ITCon cid _ (TIstruct SClass _), rawArgs)
            | Just cls <- findSClass symt (CTypeclass cid)
            , isPreClass cls
            , length rawArgs == length (csig cls) ->
                let args = map normFn rawArgs
                in  List.foldl'
                      (\(m, !changed) (rowIdx, bs) ->
                         let key  = (cid, rowIdx, boolCompress (map not bs) args)
                             outs = boolCompress bs args
                         in  case M.lookup key m of
                               Nothing -> (M.insert key (S.singleton outs) m, changed)
                               Just prevSet
                                 | S.member outs prevSet -> (m, changed)
                                 | otherwise -> (M.insert key (S.insert outs prevSet) m, True))
                      (mp0, False)
                      (zip [0 :: Int ..] (soundPreClassFDRows ai cls))
          _ -> (mp0, False)

rebuildPreFDMap :: Bool -> SymTab -> (IType -> IType) -> [IType] -> (PreFDMap, Bool)
rebuildPreFDMap ai symt normFn dicts =
    List.foldl' (\(mp, !ch) dt ->
                   let (mp1, ch1) = insertPreFD ai symt normFn dt mp
                   in  (mp1, ch || ch1))
                (M.empty, False)
                (reverse dicts)

maskPreFDs :: (IType -> Bool) -> PreFDMap -> PreFDMap
maskPreFDs touches =
    M.mapMaybeWithKey
      (\(_, _, inps) outSet ->
         if any touches inps
         then Nothing
         else let outSet' = S.filter (not . any touches) outSet
              in  if S.null outSet' then Nothing else Just outSet')

-- Sound pairwise functional-dependency improvements across normalized class
-- dictionaries in scope (closed-world built-in numeric preclasses only).
pairwiseIFDImprovements :: Bool -> SymTab -> [IType] -> [(IType, IType)]
pairwiseIFDImprovements ai symt normDicts =
    let stepFD (mp, pairs) dt =
            if isTypeEqIType dt then (mp, pairs)
            else case splitITAp dt of
                   (ITCon cid _ (TIstruct SClass _), args)
                     | Just cls <- findSClass symt (CTypeclass cid)
                     , isPreClass cls
                     , length args == length (csig cls) ->
                       List.foldl'
                         (\(m, acc) (rowIdx, bs) ->
                            let key = (cid, rowIdx, boolCompress (map not bs) args)
                                outs = boolCompress bs args
                            in  case M.lookup key m of
                                  Nothing -> (M.insert key outs m, acc)
                                  Just prevOuts ->
                                      let diffPairs = [ (o1, o2)
                                                      | (o1, o2) <- zip prevOuts outs
                                                      , o1 /= o2 ]
                                      in  (m, reverse diffPairs ++ acc))
                         (mp, pairs)
                         (zip [0 :: Int ..] (soundPreClassFDRows ai cls))
                   _ -> (mp, pairs)
    in  reverse (snd (List.foldl' stepFD (M.empty, []) normDicts))

ikToCKind :: IKind -> Kind
ikToCKind IKStar        = KStar
ikToCKind IKNum         = KNum
ikToCKind IKStr         = KStr
ikToCKind (IKFun k1 k2) = Kfun (ikToCKind k1) (ikToCKind k2)

-- Sound coherent global-instance output improvements for a normalized class
-- dictionary in scope, delegating directly to TCMisc.probeCoherentGivenImprovement
-- so TCheck, IConv, and ISyntaxCheck share ordered lookup and premise solving.
coherentIInstImprovements
    :: Flags -> SymTab -> M.Map Id IKind
    -> EC.EquivClasses IType -> [(IType, IType)] -> [IType] -> IType
    -> [(IType, IType)]
coherentIInstImprovements flags symt km opaqueEC extraNumPairs allNormDicts dt =
    case splitITAp dt of
      (ITCon cid _ (TIstruct SClass _), iArgs)
        | not (isTypeEqDictId cid)
        , not (any hasITForAll iArgs)
        , Just cls <- findSClass symt (CTypeclass cid)
        , not (isPreClass cls)
        , length iArgs == length (csig cls) ->
            let ai = allowIncoherentMatches flags
                rows = soundFDRows ai cls
            in  if not (any (\bs -> not (all isGroundInjectiveIType (boolCompress bs iArgs))) rows)
                then []
                else case convDictsAndTarget dt of
                       Nothing -> []
                       Just (boundTVs, givenPreds, curCanon, numPairsC, pGiven) ->
                         let boundSet = S.fromList boundTVs
                             probeTI = do
                                 addBoundTVs boundTVs
                                 expls <- mapM mkEPred givenPreds
                                 addExplPreds expls
                                 clsNum <- numEqCls
                                 let curDer =
                                       [ EPred (mkNumInstBody (predToType pNum)) pNum
                                       | (nl, nr) <- numPairsC
                                       , let pNum = IsIn clsNum [nl, nr] ]
                                 probeCoherentGivenImprovement
                                     noPosition ai boundTVs boundSet expls
                                     curCanon curDer Nothing pGiven
                         in  case tiResult (runTI flags False symt probeTI) of
                               Right outPairs ->
                                   [ (iConvT flags symt l, iConvT flags symt r)
                                   | (l, r) <- outPairs ]
                               Left _ -> []
      _ -> []
  where
    convArg :: Maybe Kind -> (M.Map Id TyVar, [TyVar]) -> IType
            -> Maybe ((M.Map Id TyVar, [TyVar]), Type)
    convArg _ _ (ITForAll {}) = Nothing
    convArg _ st (ITNum n)    = Just (st, TCon (TyNum n noPosition))
    convArg _ st (ITStr s)    = Just (st, TCon (TyStr s noPosition))
    convArg _ st (ITCon i ik s) =
        Just (st, TCon (TyCon i (Just (ikToCKind ik)) s))
    convArg mExpK st@(vMap, revTVs) (ITVar v) =
        case M.lookup v vMap of
          Just tv0 -> Just (st, TVar tv0)
          Nothing ->
              case fmap ikToCKind (M.lookup v km) of
                Just ck ->
                    let tv0 = TyVar v noTyVarNo ck
                    in  Just ((M.insert v tv0 vMap, tv0 : revTVs), TVar tv0)
                Nothing ->
                    case mExpK of
                      Just ck ->
                          let tv0 = TyVar v noTyVarNo ck
                          in  Just ((M.insert v tv0 vMap, tv0 : revTVs), TVar tv0)
                      Nothing -> Nothing
    convArg _ st0 (ITAp f a) = do
        (st1, tf) <- convArg Nothing st0 f
        let mArgK = case kind tf of
                      Kfun ka _ -> Just ka
                      _         -> Nothing
        (st2, ta) <- convArg mArgK st1 a
        return (st2, TAp tf ta)

    convArgs :: [Kind] -> (M.Map Id TyVar, [TyVar]) -> [IType]
             -> Maybe ((M.Map Id TyVar, [TyVar]), [Type])
    convArgs [] st [] = Just (st, [])
    convArgs (k : ks) st0 (x : xs) = do
        (st1, tx) <- convArg (Just k) st0 x
        (st2, txs) <- convArgs ks st1 xs
        return (st2, tx : txs)
    convArgs _ _ _ = Nothing

    convDict :: (M.Map Id TyVar, [TyVar]) -> IType
             -> Maybe ((M.Map Id TyVar, [TyVar]), Pred.Pred)
    convDict st0 dTy =
        case splitITAp dTy of
          (ITCon cid _ (TIstruct SClass _), as)
            | not (isTypeEqDictId cid)
            , Just cls <- findSClass symt (CTypeclass cid)
            , length as == length (csig cls) -> do
                (st1, tas) <- convArgs (map tv_kind (csig cls)) st0 as
                return (st1, IsIn cls tas)
          _ -> Nothing

    convDictsAndTarget
        :: IType -> Maybe ([TyVar], [Pred.Pred], EqCanon, [(Type, Type)], Pred.Pred)
    convDictsAndTarget targetDt = do
        (st1, pGiven) <- convDict (M.empty, []) targetDt
        let stepGivens (stAcc, accPs) dG =
                case convDict stAcc dG of
                  Just (stNext, pG) -> (stNext, pG : accPs)
                  Nothing           -> (stAcc, accPs)
            (st2, revGivens) = List.foldl' stepGivens (st1, []) allNormDicts
            stepCls (stAcc, ecAcc, numAcc) cls =
                let convMembers stM [] = (stM, [])
                    convMembers stM (m : ms) =
                        case convArg Nothing stM m of
                          Just (stM', tm) ->
                              let (stM'', tms) = convMembers stM' ms
                              in  (stM'', tm : tms)
                          Nothing -> convMembers stM ms
                    (stNext, cMembers) = convMembers stAcc cls
                in  case cMembers of
                      (tm0 : tms@(_ : _))
                        | kind tm0 == KNum ->
                            let kPairs = [ (tm0, tm) | tm <- tms, kind tm == KNum ]
                            in  (stNext, ecAcc, reverse kPairs ++ numAcc)
                        | otherwise ->
                            let ecNext = List.foldl' (\e tm ->
                                                       if kind tm == kind tm0 && tm /= tm0
                                                       then EC.equate tm0 tm e
                                                       else e)
                                                     ecAcc tms
                            in  (stNext, ecNext, numAcc)
                      _ -> (stNext, ecAcc, numAcc)
            (st3, cEC, revNumFromEC) = List.foldl' stepCls (st2, EC.empty, []) (EC.classes opaqueEC)
            stepNumPair (stAcc, accN) (nl, nr) =
                case convArg (Just KNum) stAcc nl of
                  Just (stA, tl) ->
                      case convArg (Just KNum) stA nr of
                        Just (stB, tr) -> (stB, (tl, tr) : accN)
                        Nothing        -> (stAcc, accN)
                  Nothing -> (stAcc, accN)
            ((_, revFinalTVs), revAllNums) = List.foldl' stepNumPair (st3, revNumFromEC) extraNumPairs
            curCanon = buildEqCanon nullSubst cEC
        return (reverse revFinalTVs, reverse revGivens, curCanon, reverse revAllNums,
                apEqSub curCanon pGiven)

-- Generate type-function equivalences `(isSound, ATF params, target)` from a
-- class dictionary type.  Shared between IConv and ISyntaxCheck.
atfEqsFromDict :: Bool -> SymTab -> IType -> [(Bool, IType, IType)]
atfEqsFromDict ai symt dictType =
    let (hd, classArgs) = splitITAp dictType
        nthMaybe idx xs
            | idx < 0   = Nothing
            | otherwise = case drop idx xs of
                            (x : _) -> Just x
                            []      -> Nothing
    in case hd of
         ITCon cid _ _
           | not (isTypeEqDictId cid)
           , Just cls <- findSClass symt (CTypeclass cid) ->
             [ (isSoundATF ai cls pIdxs tIdx,
                List.foldl' ITAp (ITCon atfId (iConvK atfK) ti) paramArgs,
                targetArg)
             | (TyCon atfId (Just atfK) ti, pIdxs, tIdx) <- assocTypes cls
             , Just targetArg <- [nthMaybe tIdx classArgs]
             , Just paramArgs <- [mapM (`nthMaybe` classArgs) pIdxs]
             ]
         _ -> []

occursProperISubterm :: IType -> IType -> Bool
occursProperISubterm needle haystack =
    needle /= haystack && hasSub haystack
  where
    hasSub t = t == needle || case t of
                                ITAp f a -> hasSub f || hasSub a
                                _        -> False

-- Rewrite whole opaque/associated-type IType terms using Changed sharing.
-- Every recursive `depth + 1` step inserts a distinct key `t1` of `atfMap`
-- into `vis`, so `depth` is bounded by `M.size atfMap`.
rewriteIATFs :: M.Map IType IType -> IType -> IType
rewriteIATFs atfMap t0
    | M.null atfMap = t0
    | otherwise     = changedOrId (go (0 :: Int) S.empty) t0
  where
    maxDepth = M.size atfMap
    go _      _   (ITForAll {}) = Unchanged
    go !depth vis t
        | depth > maxDepth =
            internalError ("IConv.rewriteIATFs: exceeded map size bound: " ++
                           ppReadable (depth, maxDepth, t))
        | S.member t vis = Unchanged
        | otherwise =
            let subC = case t of
                         ITAp f a -> changed2 normITAp f a (go depth vis f) (go depth vis a)
                         _        -> Unchanged
                t1 = case subC of
                       Changed x -> x
                       Unchanged -> t
            in  case M.lookup t1 atfMap of
                  Just rep
                    | rep /= t1
                    , not (S.member t1 vis)
                    , not (S.member rep vis) ->
                        case go (depth + 1) (S.insert t1 vis) rep of
                          Changed rep' -> Changed rep'
                          Unchanged    -> Changed rep
                  _ -> subC

-- Shared IType equality-saturation engine used by both IConv and ISyntaxCheck.
-- When `mKind` is `Just kc` (ISyntaxCheck), kind-# pairs are diverted to
-- `numPairs` and variable bindings check `km` and `kc`; when `mKind` is
-- `Nothing` (IConv), type-checked dictionary equalities normalize directly.
-- Non-terminating user equalities are already rejected by TCheck.enterEqScope
-- (`ETypeStackOverflow`), so exceeding `maxRounds` here is a broken compiler
-- invariant (`internalError`).
saturateITypeEqs
    :: Flags -> SymTab
    -> (IType -> IType)
    -> Maybe (IType -> Maybe IKind)
    -> M.Map Id IKind
    -> [IType]
    -> M.Map Id IType
    -> M.Map IType IType
    -> (M.Map Id IType, EC.EquivClasses IType, M.Map IType IType, [(IType, IType)])
saturateITypeEqs flags symt normBase mKind km dicts' initEqMap initOpMap =
    let ai = allowIncoherentMatches flags
        isIAp (ITAp _ _) = True
        isIAp _          = False
        isATFRoot x =
            case splitITAp x of
              (ITCon _ _ (TIatf {}), _) -> True
              _ -> False
        hasInjHead x =
            case splitITAp x of
              (hd, _) -> isInjectiveITCon hd
        itypeSize :: IType -> Int
        itypeSize (ITAp f a) = 1 + itypeSize f + itypeSize a
        itypeSize (ITForAll _ _ b) = 1 + itypeSize b
        itypeSize _ = 1
        cmpIdLex i1 i2 =
            compare (getIdBaseString i1, getIdQualString i1)
                    (getIdBaseString i2, getIdQualString i2)
        cmpITypeLex (ITCon i1 k1 _) (ITCon i2 k2 _) =
            case cmpIdLex i1 i2 of
              EQ -> compare (ikToCKind k1) (ikToCKind k2)
              o  -> o
        cmpITypeLex (ITCon {}) _          = LT
        cmpITypeLex _          (ITCon {}) = GT
        cmpITypeLex (ITNum n1) (ITNum n2) = compare n1 n2
        cmpITypeLex (ITNum _)  _          = LT
        cmpITypeLex _          (ITNum _)  = GT
        cmpITypeLex (ITStr s1) (ITStr s2) = compare (getFString s1) (getFString s2)
        cmpITypeLex (ITStr _)  _          = LT
        cmpITypeLex _          (ITStr _)  = GT
        cmpITypeLex (ITVar i1) (ITVar i2) = cmpIdLex i1 i2
        cmpITypeLex (ITVar _)  _          = LT
        cmpITypeLex _          (ITVar _)  = GT
        cmpITypeLex (ITAp f1 a1) (ITAp f2 a2) =
            case cmpITypeLex f1 f2 of
              EQ -> cmpITypeLex a1 a2
              o  -> o
        cmpITypeLex (ITAp _ _) _          = LT
        cmpITypeLex _          (ITAp _ _) = GT
        cmpITypeLex (ITForAll i1 k1 b1) (ITForAll i2 k2 b2) =
            case cmpIdLex i1 i2 of
              EQ -> case compare (ikToCKind k1) (ikToCKind k2) of
                      EQ -> cmpITypeLex b1 b2
                      o  -> o
              o  -> o
        repTuple cls x =
            (any (\y -> occursProperISubterm y x) cls,
             isATFRoot x,
             not (hasInjHead x),
             isIAp x,
             not (S.null (fTVars x)),
             itypeSize x)
        cmpRep cls x1 x2 =
            case comparing (repTuple cls) x1 x2 of
              EQ -> cmpITypeLex x1 x2
              o  -> o
        subEq eqm x = if M.null eqm then x else tSubstBatch eqm x
        normWith eqm opMap t0 =
            let t1 = normBase (subEq eqm t0)
                t2 = rewriteIATFs opMap t1
            in  if t2 == t1 then t1 else normBase (subEq eqm t2)
        buildOpMap eqm ecRaw =
            let normM x = normBase (subEq eqm x)
                reEq acc cls =
                    case map normM cls of
                      (m0 : ms) -> List.foldl' (\ecA m -> if m == m0 then ecA else EC.equate m0 m ecA) acc ms
                      []        -> acc
                ecNorm = List.foldl' reEq EC.empty (EC.classes ecRaw)
                addCls mp cls =
                    case cls of
                      (_ : _ : _) ->
                          let rep = List.minimumBy (cmpRep cls) cls
                          in  List.foldl' (\m x -> if x == rep || hasInjHead x || occursProperISubterm x rep
                                                   then m
                                                   else M.insert x rep m)
                                          mp cls
                      _ -> mp
            in  (ecNorm, List.foldl' addCls M.empty (EC.classes ecNorm))
        composeISub u rhs eqm =
            let eqm1 = M.map (normBase . tSubst u rhs) eqm
            in  M.insert u rhs eqm1
        sameKind a b =
            case mKind of
              Nothing -> True
              Just kc -> kc a == kc b
        isNumPair a b =
            case mKind of
              Nothing -> False
              Just kc -> kc a == Just IKNum && kc b == Just IKNum
        canBindKind u rhs =
            case mKind of
              Nothing -> True
              Just kc -> M.member u km && kc (ITVar u) == kc rhs && kc (ITVar u) /= Just IKNum
        decomposePair visPairs st@(eqm, opEC, opMap, numPairs, numSet) (rawL, rawR)
            | hasITForAll rawL || hasITForAll rawR = st
            | otherwise =
                let l = normWith eqm opMap rawL
                    r = normWith eqm opMap rawR
                in  if l == r || S.member (l, r) visPairs
                    then st
                    else if isNumPair l r
                    then if S.member (l, r) numSet
                         then st
                         else (eqm, opEC, opMap, (l, r) : numPairs, S.insert (l, r) numSet)
                    else case (splitITAp l, splitITAp r) of
                           ((hd1, as1), (hd2, as2))
                             | isInjectiveITCon hd1 && isInjectiveITCon hd2
                             , hd1 == hd2 && length as1 == length as2
                             , and (zipWith sameKind as1 as2) ->
                               let visPairs' = S.insert (l, r) visPairs
                               in  List.foldl' (decomposePair visPairs') st (zip as1 as2)
                           _ ->
                               let canBind u rhs =
                                       canBindKind u rhs &&
                                       not (M.member u eqm) &&
                                       not (S.member u (fTVars rhs)) &&
                                       all (\v -> not (M.member v eqm)) (S.toList (fTVars rhs))
                               in  case (l, r) of
                                     (ITVar u, rhs) | canBind u rhs ->
                                         let eqm' = composeISub u rhs eqm
                                             (opEC', opMap') = buildOpMap eqm' opEC
                                         in  (eqm', opEC', opMap', numPairs, numSet)
                                     (lhs, ITVar v) | canBind v lhs ->
                                         let eqm' = composeISub v lhs eqm
                                             (opEC', opMap') = buildOpMap eqm' opEC
                                         in  (eqm', opEC', opMap', numPairs, numSet)
                                     _ | sameKind l r ->
                                         let opEC1 = EC.equate l r opEC
                                             (opEC', opMap') = buildOpMap eqm opEC1
                                         in  (eqm, opEC', opMap', numPairs, numSet)
                                       | otherwise -> st
        ecPairs ecVal =
            [ (m0, m)
            | (m0 : ms) <- EC.classes ecVal
            , m <- ms ]
        maxRounds = 2 * max (M.size km) 8 + 32
        saturate !roundNo (eqm, opEC, opMap, prevAtf, numPairs, numSet)
            | roundNo >= maxRounds =
                internalError ("IConv.saturateITypeEqs: exceeded round bound: " ++
                               ppReadable (roundNo, maxRounds, dicts'))
            | otherwise =
                let (atfDirect, opEC1, opMap1) =
                        List.foldl'
                          (\(dirM, ecAcc, mAcc) dt ->
                             if isTypeEqIType dt then (dirM, ecAcc, mAcc)
                             else let curOp = M.union mAcc dirM
                                      dt' = normWith eqm curOp dt
                                  in  List.foldl'
                                        (\(dm, ea, ma) (sound, lhs, rhs) ->
                                           if not sound || hasITForAll lhs || hasITForAll rhs
                                           then (dm, ea, ma)
                                           else let curOpInner = M.union ma dm
                                                    lhs' = case splitITAp lhs of
                                                             (atfCon, pArgs) ->
                                                               List.foldl' ITAp atfCon (map (normWith eqm curOpInner) pArgs)
                                                    rhs' = normWith eqm curOpInner rhs
                                                in  case M.lookup lhs' dm of
                                                      Just _  -> (dm, ea, ma)
                                                      Nothing ->
                                                          let dm' = M.insert lhs' rhs' dm
                                                          in  if S.null (fTVars lhs')
                                                              then let ea1 = EC.equate lhs' rhs' ea
                                                                       (ea', ma') = buildOpMap eqm ea1
                                                                   in  (dm', ea', ma')
                                                              else (dm', ea, ma))
                                        (dirM, ecAcc, mAcc)
                                        (atfEqsFromDict ai symt dt'))
                          (M.empty, opEC, opMap)
                          dicts'
                    combinedOp1 = M.union opMap1 atfDirect
                    normDicts = map (normWith eqm combinedOp1) dicts'
                    fdInputs = pairwiseIFDImprovements ai symt normDicts
                    instInputs = concatMap (coherentIInstImprovements flags symt km opEC1 numPairs normDicts) normDicts
                    eqInputs =
                        [ (a, b)
                        | dt <- dicts'
                        , (ITCon cid _ _, [a, b]) <- [splitITAp dt]
                        , isTypeEqDictId cid ]
                        ++ fdInputs
                        ++ instInputs
                        ++ ecPairs opEC1
                    (eqm1, opEC2, opMap2, numPairs1, numSet1) =
                        List.foldl' (decomposePair S.empty) (eqm, opEC1, opMap1, numPairs, numSet) eqInputs
                    atfDirect1 = M.map (normWith eqm1 opMap2) atfDirect
                in  if eqm1 == eqm && opMap2 == opMap && atfDirect1 == prevAtf && S.size numSet1 == S.size numSet
                    then (eqm1, opEC2, M.union opMap2 atfDirect1, numPairs1)
                    else saturate (roundNo + 1) (eqm1, opEC2, opMap2, atfDirect1, numPairs1, numSet1)
        initEC = List.foldl' (\ecA (k, v) -> if S.null (fTVars k) then EC.equate k v ecA else ecA)
                             EC.empty (M.toList initOpMap)
        initOp = M.filterWithKey (\k v -> S.null (fTVars k) && not (hasInjHead k) && not (occursProperISubterm k v))
                                 initOpMap
    in  saturate 0 (initEqMap, initEC, initOp, M.empty, [], S.empty)

addDictATFs :: Flags -> SymTab -> IType -> CEnv a -> CEnv a
addDictATFs flags symt dictTy cenv@(CEnv m km varSub opaqueMap hasEq pendFD dicts dictSet preFDs)
    | not (isClassDictIType dictTy) = cenv
    | S.member dictTy dictSet       = cenv
    | otherwise =
        let (dictSet', freshSupers) = expandISuperDicts flags symt dictSet dictTy
        in  if null freshSupers
            then cenv
            else
              let ai = allowIncoherentMatches flags
                  revFresh = reverse freshSupers
                  dicts' = revFresh ++ dicts
                  hasAnyAtf = any (not . null . atfEqsFromDict ai symt) revFresh
                  prelimOp =
                      if not hasAnyAtf || hasEq || not (M.null varSub)
                      then opaqueMap
                      else List.foldl'
                             (\acc dt ->
                                let dt' = normCEnvMaps varSub acc dt
                                in  List.foldl'
                                      (\mAcc (sound, lhs, rhs) ->
                                         if not sound || hasITForAll lhs || hasITForAll rhs
                                         then mAcc
                                         else let lhs' = case splitITAp lhs of
                                                           (atfCon, pArgs) ->
                                                             List.foldl' ITAp atfCon (map (normCEnvMaps varSub mAcc) pArgs)
                                                  rhs' = normCEnvMaps varSub mAcc rhs
                                              in  if lhs' == rhs' || occursProperISubterm lhs' rhs'
                                                  then mAcc
                                                  else M.insert lhs' rhs' mAcc)
                                      acc
                                      (atfEqsFromDict ai symt dt'))
                             opaqueMap
                             revFresh
                  normPrelim = normCEnvMaps varSub prelimOp
                  (preFDs', hasNewPreFD) =
                      if hasAnyAtf && M.size prelimOp /= M.size opaqueMap
                      then rebuildPreFDMap ai symt normPrelim dicts'
                      else List.foldl'
                             (\(mp, !ch) dSup ->
                                let (mp1, ch1) = insertPreFD ai symt normPrelim dSup mp
                                in  (mp1, ch || ch1))
                             (preFDs, False)
                             revFresh
                  freshCoherentFD = any (mayTriggerCoherentFD ai symt . normPrelim) revFresh
                  pendFD' = pendFD || freshCoherentFD
                  newHasEq =
                      hasEq ||
                      hasNewPreFD ||
                      any (mayRefineIDict ai symt normPrelim) revFresh
              in  if not newHasEq && M.null varSub
                  then CEnv m km varSub prelimOp False pendFD' dicts' dictSet' preFDs'
                  else if (hasEq || not (M.null varSub)) &&
                          not hasAnyAtf &&
                          not hasNewPreFD &&
                          not freshCoherentFD &&
                          not pendFD &&
                          not (any isTypeEqIType revFresh)
                  then CEnv m km varSub opaqueMap True False dicts' dictSet' preFDs'
                  else let (finalVSub, _, finalOpMap, _) =
                               saturateITypeEqs flags symt id Nothing km dicts' varSub opaqueMap
                           normPost = normCEnvMaps finalVSub finalOpMap
                           pendAfter =
                               pendFD' &&
                               any (mayTriggerCoherentFD ai symt . normPost) dicts'
                           (preFDsFinal, _) =
                               if finalVSub == varSub && finalOpMap == prelimOp
                               then (preFDs', False)
                               else rebuildPreFDMap ai symt normPost dicts'
                       in  CEnv m km finalVSub finalOpMap True pendAfter dicts' dictSet' preFDsFinal

maskCEnvVars :: [TyVar] -> CEnv a -> CEnv a
maskCEnvVars vs cenv@(CEnv m km varSub opMap hasEq pendFD dicts dictSet preFDs)
    | null vs = cenv
    | M.null varSub && M.null opMap && null dicts =
        cenv { ce_kinds = List.foldl' (\acc (TyVar vId _ k) -> M.insert vId (iConvK k) acc) km vs }
    | otherwise =
        let vsSet   = S.fromList [ vId | TyVar vId _ _ <- vs ]
            km'     = List.foldl' (\acc (TyVar vId _ k) -> M.insert vId (iConvK k) acc) km vs
            touches t = not (S.disjoint vsSet (aTVars t))
            anyDictTouches = any touches dicts
            varSub' = if M.null varSub then varSub
                      else M.filterWithKey (\k rhs -> not (S.member k vsSet) && not (touches rhs)) varSub
            opMap'  = if M.null opMap then opMap
                      else M.filterWithKey (\k rhs -> not (touches k) && not (touches rhs)) opMap
        in  if not anyDictTouches && M.size varSub' == M.size varSub && M.size opMap' == M.size opMap
            then cenv { ce_kinds = km' }
            else
              let dicts'   = if anyDictTouches then filter (not . touches) dicts else dicts
                  dictSet' = if anyDictTouches then S.fromList dicts' else dictSet
                  preFDs'  = if M.null preFDs then preFDs else maskPreFDs touches preFDs
                  hasEq'   = (hasEq && not (null dicts')) || not (M.null varSub')
                  pendFD'  = pendFD && not (null dicts')
              in  CEnv m km' varSub' opMap' hasEq' pendFD' dicts' dictSet' preFDs'

normCEnvMaps :: M.Map Id IType -> M.Map IType IType -> IType -> IType
normCEnvMaps varSub opMap t0
    | M.null varSub && M.null opMap = t0
    | M.null opMap                  = tSubstBatch varSub t0
    | M.null varSub                 = rewriteIATFs opMap t0
    | otherwise =
        let t1 = tSubstBatch varSub t0
            t2 = rewriteIATFs opMap t1
        in  if t2 == t1 then t1 else tSubstBatch varSub t2

normCEnvType :: CEnv a -> IType -> IType
normCEnvType (CEnv _ _ varSub opMap _ _ _ _ _) = normCEnvMaps varSub opMap

iConvPackage :: ErrorHandle -> Flags -> SymTab ->
               CATFCache -> CPackage -> IO (IPackage a)
iConvPackage errh flags r ctypeATFCache (CPackage pi _ _ _ _ ds _) =
    return (IPackage pi [] ps ds' itypeATFCache)
  where ds' = concatMap (iConvD errh flags pi r (mkCEnv env) pvs) ds
        env = M.fromList ([(i, ICon i (ICDef t e)) | IDef i t e _ <- ds'])
        pvs = map IVar tmpVarIds
        ps = [ qualP p | CPragma p <- ds ]
        qualP (Pproperties i ps) = Pproperties (qualId pi i) ps
        qualP (Pnoinline is)     = Pnoinline (map (qualId pi) is)
        convT = iConvT flags r
        itypeATFCache = M.mapKeys (\(i, ts) -> (i, map convT ts))
                                  (M.map convT ctypeATFCache)


iConvDef :: ErrorHandle -> Flags -> SymTab -> IPackage a -> CDefn -> IDef a
iConvDef errh flags r (IPackage pi _ _ ds _) def =
    let env = mkCEnv $ M.fromList ([(i, ICon i (ICDef t e)) | IDef i t e _ <- ds])
        pvs = map IVar tmpVarIds
    in  case iConvD errh flags pi r env pvs def of
        [d] -> d
        ds -> internalError ("iConvDef " ++ ppReadable ds ++ ppReadable def)

iConvVar :: Flags -> SymTab -> CEnv a -> Id -> IExpr a
iConvVar flags r cenv i =
        --trace ("lookup " ++ ppReadable i ++ show env) $
        case M.lookup i (ce_vars cenv) of
        Just (IVar i') -> IVar (setIdPosition (getIdPosition i) i')
        Just e  -> e
        Nothing ->
                case findVar r i of
                Just (VarInfo VarPrim (_ :>: sc) _ _) -> ICon i (ICPrim (iConvSc flags r sc) (toPrim i))
                Just (VarInfo (VarForg name mps) (_ :>: sc) _ _) ->
                        let t = iConvSc flags r sc
                            -- inputs are grouped per argument;
                            -- foreign functions have one (unsplit) port per argument,
                            -- so each inner list is a singleton.
                            -- A single-output foreign function may be polymorphic
                            -- (e.g. Fork's `Bit n -> Bit m`), whose port sizes are
                            -- type variables that addSizes cannot read; the sizes
                            -- are not used for a single output, so just record 0.
                            ops' = case mps of
                                   Just (ips, [op]) -> Just (map (\ip -> [(ip, 0)]) ips, [(op, 0)])
                                   Just (ips, ops) -> Just (addSizes ips ops [] t)
                                   Nothing -> Nothing
                            addSizes (i:is) ops ins (ITAp (ITAp arr (ITAp bit (ITNum n))) r) | arr == itArrow && bit == itBit =
                                addSizes is ops ([(i, n)]:ins) r
                            addSizes [] ops ins t = (reverse ins, zip ops (bitTupleSizes t))
                            addSizes is ops ins t = internalError ("addSizes mismatch: " ++ ppReadable (is, ops, ins, t))
                        in  ICon i (ICForeign t name False ops' Nothing)
                Just (VarInfo VarMeth (_ :>: Forall _ ((pp:_) :=> _)) _ _) ->
                    let (IsIn cl _) = removePredPositions pp
                    in iConvField flags r (typeclassId $ name cl) i
                Just (VarInfo VarDefn (_ :>: sc) _ _) ->
                    let t = iConvSc flags r sc
                    in  -- XXX should we use an error for the value
                        -- XXX so that it isn't silently used?
                        -- XXX (see similar code in GenBin)
                        ICon i (ICDef t (icUndetAt (getIdPosition i) t UNoMatch))
                _ -> IVar i

-- XXX is this really worthwhile now?
iConvTask :: SymTab -> Id -> IType -> IExpr a
iConvTask r i it =
   case findVar r i of
        -- only care about name - no "port-magic" for $display and friends
        Just (VarInfo (VarForg name _) _ _ _) ->
            -- trace("iConvTask: " ++ ppReadable it) $
            (ICon i (ICForeign it name False Nothing Nothing))
        Just x  -> internalError ("iConvTask: foreign function info for " ++
                            (show i) ++ " not expected.\n" ++ ppReadable x )
        Nothing -> internalError ("iConvTask: foreign function info for " ++
                            (show i) ++ " not found.\n" ++ ppReadable r )


addVar :: Id -> IExpr a -> CEnv a -> CEnv a
addVar i e cenv =
        --trace ("add " ++ ppReadable (i,e)) $
        cenv { ce_vars = M.insert i e (ce_vars cenv) }

type IPVars a = [IExpr a]

-----

iConvD :: ErrorHandle -> Flags -> Id -> SymTab -> CEnv a -> IPVars a ->
          CDefn -> [IDef a]
iConvD errh flags pi r env pvs (CValueSign (CDefT i vs qt cs)) =
    case iConvVS errh flags r env pvs i vs qt cs of
        (i, t, e) -> [IDef (qualId' pi i) t e [] ]
        -- ^ start out with no DefProps; they will be added in IExpand
iConvD errh flags pi r env pvs (CValueSign (CDef i qt cs)) =
    internalError "iConvD"
iConvD _ _ _ _ _ _ _ = []

-- only qualify non-instance names
qualId' :: Id -> Id -> Id
qualId' pi i = if tilde `elem` getIdString i then i else qualId pi i
  where tilde = case getFString fsTilde of
                  [c] -> c
                  _ -> internalError "IConv.qualId': unexpected tilde string"

iConvVS :: ErrorHandle
           -> Flags
           -> SymTab
           -> CEnv a
           -> IPVars a
           -> Id
           -> [TyVar]
           -> CQType
           -> [CClause]
           -> (Id, IType, IExpr a)
iConvVS errh flags r env pvs i vs (CQType _ t) cs =
        let envMasked = maskCEnvVars vs env
            t' = iConvT flags r t
            t'' = foldr (\ (TyVar i _ k) t -> ITForAll i (iConvK k) t) t' vs
            e' = foldr (\ (TyVar i _ k) e -> ILAM i (iConvK k) e) (iConvCs errh flags r envMasked pvs t' cs) vs
        in  --trace ("iConvCs: " ++ ppReadable vs)
            (i, t'', e')

-- expandSynN resolves ATFs before conversion to IType, so the resulting
-- IType contains no ATF applications and does not need the ATF cache.
iConvT :: Flags -> SymTab -> Type -> IType
iConvT flags s t = iConvT' flags s (expandSynN flags s t)

iConvT' :: Flags -> SymTab -> Type -> IType
iConvT' _ _ (TVar (TyVar i _ _)) = ITVar i
iConvT' _ _ (TCon (TyCon i (Just k) s)) = ITCon i (iConvK k) s
iConvT' _ _ (TCon (TyNum n _)) = ITNum n
iConvT' _ _ (TCon (TyStr s _)) = ITStr s
iConvT' flags s (TAp t1 t2) = normITAp (iConvT' flags s t1) (iConvT' flags s t2)
iConvT' flags s (TForall vs (CQType ps body)) =
    let predTyCon c args =
            let cid = typeclassId c
            in  if cid == idTypeEq || isTypeEqDictId cid
                then case args of
                       (t1 : _) ->
                         case kind t1 of
                           KNum -> tyConOf (mustFindClass s (CTypeclass idNumEq))
                           k    -> tyConOf (clsTypeEq s k)
                       [] -> internalError ("IConv.iConvT': empty TypeEq args")
                else tyConOf (mustFindClass s c)
        dictTys = [ cTApplys (TCon (predTyCon c args)) args
                  | CPred c args <- ps ]
        arrowTy = foldr fn body dictTys
        bodyITy = iConvT flags s arrowTy
    in  foldr (\(TyVar i _ k) acc -> ITForAll i (iConvK k) acc) bodyITy vs
iConvT' _ _ t = internalError("iConvT': " ++ ppReadable t)

iConvK :: Kind -> IKind
iConvK KStar = IKStar
iConvK KNum = IKNum
iConvK KStr = IKStr
iConvK (Kfun k1 k2) = IKFun (iConvK k1) (iConvK k2)
iConvK (KVar _) = internalError "iConvK"

-- Given a list of triples:
-- * a value
-- * its type
-- * the pattern that is matching against that value
-- where the value is a type variable when converting clauses (the arg)
-- and the expr of "pat <- e" when used in a guard,
-- returns back a triple:
-- * a boolean expression indicating when the pattern matches
-- * list of variable bindings from the pattern
-- * the environment updated with the variable bindings
--
iConvPs :: Flags -> SymTab -> CEnv a -> [(IExpr a, IType, CPat)] ->
           (IExpr a, [(Id, IType, IExpr a)], CEnv a)
iConvPs flags r env vtps = iConvPs' flags r env id [] (length vtps) vtps

iConvPs' :: Flags -> SymTab -> CEnv a ->
            (IExpr a -> IExpr a) -> [(Id, IType, IExpr a)] -> Int ->
            [(IExpr a, IType, CPat)] -> (IExpr a, [(Id, IType, IExpr a)], CEnv a)
iConvPs' flags r env cond bs n [] = (cond iTrue, bs, env)

iConvPs' flags r env cond bs n ((v, _, CPConTs ti i ots [CPAny _]) : ps) =
        iConvPs' flags r env (cond . isTest) bs n ps
  where ts = map (iConvT flags r) ots
        (conty, cti) = lookupConType flags ti i r
        stripEx (ITForAll _ _ body) = stripEx body
        stripEx (ITAp (ITAp arr _) resTy) = ITAp (ITAp arr resTy) itBit1
        stripEx other = internalError ("IConv.iConvPs' stripEx: " ++ ppReadable other)
        isty = underForAll conty (length ts) stripEx
        is = IAps (ICon i (ICIs isty cti)) ts [v]
        isTest = if numCon cti == 1 then id else (is `ieAnd`)

iConvPs' flags r env cond bs n ((v, _, CPConTs ti i ots [pat]) : ps) =
        --trace (ppReadable (out, outty, conty)) $
        iConvPs' flags r env (cond . isTest) bs n ((out, argType ty, pat) : ps)
  where ts = map (iConvT flags r) ots
        (conty, cti) = lookupConType flags ti i r
        mkOutTy (ITAp (ITAp arr a) r) = ITAp (ITAp arr r) a
        mkOutTy _ = internalError "IConv.iConvPs' mkOutTy"
        mkIsTy (ITAp (ITAp arr a) r) = ITAp (ITAp arr r) itBit1
        mkIsTy _ = internalError "IConv.iConvPs' mkIsTy"
        outty = underForAll conty (length ts) mkOutTy
        isty  = underForAll conty (length ts) mkIsTy
        out = IAps (ICon i (ICOut outty cti Nothing)) ts [v]
        is  = IAps (ICon i (ICIs  isty  cti)) ts [v]
        isTest = if numCon cti == 1 then id else (is `ieAnd`)
        ty = iInst conty ts
iConvPs' flags r env cond bs n ((v, _, CPConTs _ _ _ _) : ps) =
    internalError "iConvPs' CPConTs"
iConvPs' flags r env cond bs n ((v, _, CPCon i _) : ps) =
    internalError "iConvPs' CPCon"

iConvPs' flags r env cond bs n ((v, t, CPstruct _ _ fs) : ps) =
    iConvPs' flags r env cond bs (n+length fs) (foldr addP ps fs)
  where (ti, ts) = splitITApCon (normCEnvType env t)
        addP (f, p) ps =
                let sel = iConvField flags r ti f
                    selty = case sel of
                              (ICon _ (ICSel t _ _)) -> t
                              _ -> internalError "IConv.iConvPs' CPstruct: selty"
                    ty = iInst selty ts
                in  --trace ("iConvPs' " ++ ppReadable (sel, selty, ts, ty)) $
                    (IAps sel ts [v], resType ty, p) : ps

iConvPs' flags r env cond bs n ((v, t, CPVar x) : ps) =
    iConvPs' flags r (addVar x v env) cond ((x,t,v):bs) n ps
iConvPs' flags r env cond bs n ((v, t, CPAs x p) : ps) =
    iConvPs' flags r (addVar x v env) cond ((x,t,v):bs) n ((v, t, p):ps)
iConvPs' flags r env cond bs n ((v, t, CPAny p) : ps) =
    iConvPs' flags r env cond bs n ps
-- We don't handle CPLit or CPMixedLit here because TCheck removes literals
-- and replaces them with a variable and a guard
iConvPs' flags r env cond bs n _ = internalError ("iConvPs'")

iConvCs :: ErrorHandle -> Flags -> SymTab -> CEnv a ->
           IPVars a -> IType -> [CClause] -> IExpr a
iConvCs errh flags r env pvs t cs@(CClause ps _ _ : _) =
    foldr (uncurry ILam) (iConvCs' errh flags r envWithDicts pos pvs' (map (IVar . fst) vts) ts rt cs) vts
  where getArgs curEnv (_:restPs) t0 =
          case normCEnvType curEnv t0 of
            ITAp (ITAp arr a) r_ty | arr == itArrow ->
                let nextEnv = addDictATFs flags r a curEnv
                    (finalEnv, moreArgs, resTy) = getArgs nextEnv restPs r_ty
                in  (finalEnv, a : moreArgs, resTy)
            t_bad -> internalError ("getArgs: " ++ ppReadable t_bad)
        getArgs curEnv [] rt0 = (curEnv, [], normCEnvType curEnv rt0)
        (envWithDicts, ts, rt) = getArgs env ps t
        pickVar (CPVar v) _ = v
        pickVar _ (IVar v) = v
        pickVar p v = internalError ("iConvCs.pickVar: " ++ show (p, v))
        vts = zipWith3 (\ p iv t_a -> (pickVar p iv, t_a)) ps pvs ts
        pvs' = drop (length ps) pvs
        pos = getPosition ps
iConvCs errh flags r env pvs t [] = internalError "IConv.iConvCs: []"

iConvCs' :: ErrorHandle -> Flags -> SymTab -> CEnv a
         -> Position -> IPVars a -> [IExpr a] -> [IType] -> IType -> [CClause]
         -> IExpr a
iConvCs' errh flags r env pos pvs (v:vs) (t_v:t_vs) t [] =
    -- take the position of the first scrutinee if you can
    buildUndefNoMatchPos flags r env (v,t_v) t
iConvCs' errh flags r env pos pvs _ _ t [] =
    -- take the position of the case if you can't
    buildUndef flags r env pos UNoMatch t
iConvCs' errh flags r env pos pvs vs ts t (c:cs) =
    ieIf t cond rhs (iConvCs' errh flags r env pos pvs vs ts t cs)
  where (cond, rhs) = iConvC errh flags r env pvs vs ts c

iConvC :: ErrorHandle -> Flags -> SymTab -> CEnv a ->
          IPVars a -> [IExpr a] -> [IType] -> CClause -> (IExpr a, IExpr a)
iConvC errh flags r env pvs vs ts (CClause ps qs e) =
    let (p1, _, env') = iConvPs flags r env (zip3 vs ts ps)
        (p2, bindFn, env'') = iConvQs errh flags r env' pvs qs
    in  (ieAnd p1 p2, bindFn $ iConvE errh flags r env'' pvs e)

-- Given:
-- * a list of guards
-- returns a triple:
-- * a boolean for when the guards match
-- * the bindings for the pattern variables, expressed as let blocks
--   (we used to return the environment with these bindings,
--    but that doesn't work)
-- * the environment updated to refer to those bound variable names
--   (rather than inline the expressions they are bound to)
--
-- Note: This used to consume "pvs" to create a new binding for when
-- the guard "C v <- e" is encountered.  The intention was to create
-- the syntax "let a = e" and then add "v = selFn a" to the environment,
-- which would properly capture the scope of free vars in "e".  However,
-- it was actually adding "v = selFn e" and adding "let a = e" to the
-- wrong place.  This opened up Bug 1753, which was fixed by returning
-- the bindings that need to be added to the syntax.  However, it also
-- changed what the bindings were; we go ahead and create "let v = selFn e"
-- and never declare "a", which has the advantage of allowing "v" to be
-- preserved if it's a name that has meaning to the user (but is there an
-- efficiency trade-off?).
--
iConvQs :: ErrorHandle -> Flags -> SymTab -> CEnv a ->
           IPVars a -> [CQual] -> (IExpr a, (IExpr a -> IExpr a), CEnv a)
iConvQs errh flags r env pvs qs = iConvQs' errh flags r env pvs id [] qs

iConvQs' :: ErrorHandle -> Flags -> SymTab -> CEnv a ->
            IPVars a -> (IExpr a -> IExpr a) -> [(Id, IType, IExpr a)] ->
            [CQual] -> (IExpr a, (IExpr a -> IExpr a), CEnv a)
iConvQs' errh flags r env pvs cond bs [] =
    let -- create let bindings
        -- (use iLetSimp, to inline names that we don't need to keep;
        -- it's OK, because inlining will rename free vars to avoid capture)
        bindFoldFn e_body (i,t,e) = iLetSimp i t e e_body
        eFn e = foldl bindFoldFn e bs
        -- now update the env to use those bindings rather than
        -- inlining the expressions (which gets the scoping wrong)
        envFoldFn accum_env (i,_,_) = addVar i (IVar i) accum_env
        env' = foldl envFoldFn env bs
    in  (cond iTrue, eFn, env')
iConvQs' errh flags r env pvs cond bs (CQFilter e:qs) =
    let cond' = cond . (toBit (iConvE errh flags r env pvs e) `ieAnd`)
    in  iConvQs' errh flags r env pvs cond' bs qs
iConvQs' errh flags r env pvs cond bs (CQGen ct p e:qs) =
    let e' = iConvE errh flags r env pvs e
        t = iConvT flags r ct
        -- get the updated env, because other guards might refer to the
        -- bound pattern variables; but we overwrite the bs before
        -- returning the env (see the base case above)
        (cond2, bs2, env') = iConvPs flags r env [(e', t, p)]
        new_cond = cond . (cond2 `ieAnd`)
        new_bs = bs2 ++ bs
    in  iConvQs' errh flags r env' pvs new_cond new_bs qs

-- convert definitions in a sequential let
iConvLetSeq :: ErrorHandle -> Flags -> SymTab -> CEnv a ->
               IPVars a -> [CDefl] -> (CEnv a, [(Id, IType, IExpr a)])
iConvLetSeq errh flags symtab env ipvars [] = (env, [])
iConvLetSeq errh flags symtab env ipvars
        (CLValueSign (CDefT name genvars qualtype clauses) quals : rest_defs) =
    let env_with_def = addVar name (IVar name) env
        conv_clauses env' ipvars' = -- env and ipvars modified by iAddWhen
            iConvVS errh flags symtab env' ipvars' name genvars qualtype clauses
        conv_clauses_quals = iAddWhen errh flags symtab env ipvars quals conv_clauses
        (env_final, conv_rest) =
            iConvLetSeq errh flags symtab env_with_def ipvars rest_defs
    in  (env_final, conv_clauses_quals : conv_rest)
iConvLetSeq _ _ _ _ _ _ = internalError "iConvLetSeq"

-- convert definitions in a recursive let
iConvLet :: forall a .
            ErrorHandle -> Flags -> SymTab -> CEnv a -> IPVars a -> [CDefl] ->
            (CEnv a, [(Id, IType, IExpr a)])
iConvLet errh flags r env pvs ds = answer
  where answer = case loop_test of
                   Left cycles -> -- trace "inloop" $
                                  deal_with_cycles cycles
                   Right _ -> -- trace ("iConvLet: " ++ ppReadable ds ++ "\n\n\n" ++ ppReadable ites ++ "/iconvLet") $
                              (env', ites)
        ites = map f ds'
               where
                 f (CLValueSign (CDefT i vs qt cs) me) =
                     iAddWhen errh flags r env' pvs me ite
                     where
                       ite env pvs = iConvVS errh flags r env pvs i vs qt cs
                 f _ = internalError "iConvLet.ites.f"
        d_ids = [ i | (CLValueSign (CDefT i _ _ _) _) <- ds ]
        env' = let addFn i e = addVar i (IVar i) e
               in  foldr addFn env d_ids
        is :: S.Set Id
        is = S.fromList d_ids
        graph :: SCC.Graph Id -- [(Id,[Id])]
        graph = [(i, local_is) |
                   d@(CLValueSign (CDefT i _ _ _) _) <- ds,
                   -- self-recursion is caught by unrec, below
                   let local_is =
                         filter ((/=) i)
                           (S.toList
                              ((snd (getFVDl d)) `S.intersection` is))]
        ds' :: [CDefl]
        ds' = case loop_test of
                Left cycles -> internalError "iConvLet.cycles"
                Right is' -> map unrec (reorderDs ds is')
        loop_test :: Either [[Id]] [Id]
        loop_test = SCC.tsort graph
        unrec :: CDefl -> CDefl
        unrec d@(CLValueSign (CDefT i vs qt@(CQType ctx ft) cs) me) =
           if S.member i (snd (getFVDl d)) then
           let answer =
                let prim_fix_pos = CVar (idPrimFix (getPosition i))
                    rlet = Cletrec [CLValueSign funbind []] (CApply (CTApply prim_fix_pos [ft]) [CVar _f])
                    _f = id_fun
                    pi = CPVar i
                    funbind = CDefT _f [] (CQType ctx (ft `fn` ft)) [CClause (pi:ps) qs (unpoly i e) | CClause ps qs e <- cs]
                in  CLValueSign (CDefT i vs qt [CClause [] [] rlet]) me
               in -- trace ("unrec=====\n" ++ (ppReadable d) ++ (show d) ++
                  -- {- "\nsymtab=\n" ++ (ppReadable r) ++ -}
                  -- "\n\nanswer=\n" ++ (ppReadable answer) ++ "====unrec") $
                  answer
            else
                d
        unrec d = internalError("IConv.iConvLet.unrec " ++ (ppReadable d))

        deal_with_cycles cycle_nodes =
            let
                all_nodes :: [Id]
                all_nodes = map fst graph
                non_cycle :: [CDefl]
                non_cycle = reorderDs ds $
                            all_nodes List.\\ (concat cycle_nodes)
            in iConvLet errh flags r env pvs
                   (non_cycle ++ (docycles errh ds cycle_nodes))

iAddWhen :: ErrorHandle -> Flags -> SymTab -> CEnv a
         -> IPVars a -> [CQual] -> (CEnv a -> IPVars a -> (Id, IType, IExpr a))
         -> (Id, IType, IExpr a)
iAddWhen errh flags r env pvs [] ite = ite env pvs
iAddWhen errh flags r env pvs qs ite =
    let (p, bindFn, env') = iConvQs errh flags r env pvs qs
        underLAM (ITForAll _ _ t) (ILAM v k e) vks f = underLAM t e ((v,k):vks) f
        underLAM t                e            vks f = foldl (\ e (v,k) -> ILAM v k e) (f t e) vks
    in  case ite env' pvs of
        (i, t, e') -> (i, t, underLAM t e' [] $ \ t e -> iAps icPrimWhen [t] [p, bindFn e])

-- external interface for converting expressions
iConvExpr :: ErrorHandle -> Flags -> SymTab -> Env a -> CExpr -> IExpr a
iConvExpr errh flags r env ce = iConvE errh flags r (mkCEnv env) (map IVar tmpVarIds) ce

iConvE :: ErrorHandle -> Flags -> SymTab -> CEnv a -> IPVars a ->
          CExpr -> IExpr a
-- CLam
iConvE errh flags r env pvs (Cletrec ds e) =
        let (env', ites) = iConvLet errh flags r env pvs ds
        in  foldr (uncurry3 iLetSimp) (iConvE errh flags r env' pvs e) ites
iConvE errh flags r env pvs (Cletseq defs body) =
        let (env', ites) = iConvLetSeq errh flags r env pvs defs
        in  foldr (uncurry3 iLetSimp) (iConvE errh flags r env' pvs body) ites
iConvE errh flags r env pvs (CSelectT ti i) = iConvField flags r ti i
iConvE errh flags r env pvs (CConOutT ti c) =
    let (conty, cti) = lookupConType flags ti c r
        hdrArity = case findType r ti of
                     Just (TypeInfo _ _ hdrVars _ _) -> length hdrVars
                     Nothing -> internalError ("IConv.iConvE CConOutT: missing type " ++ ppReadable ti)
        splitBinders 0 (ITForAll v k body) =
            let (_, exBnds, core) = splitBinders 0 body
            in  ([], (v, k) : exBnds, core)
        splitBinders !m (ITForAll v k body) =
            let (hdrBnds, exBnds, core) = splitBinders (m - 1) body
            in  ((v, k) : hdrBnds, exBnds, core)
        splitBinders 0 core = ([], [], core)
        splitBinders _ other =
            internalError ("IConv.iConvE CConOutT splitBinders: " ++ ppReadable other)
        (hdrBnds, exBnds, coreTy) = splitBinders hdrArity conty
        (payloadTy, scrutTy) =
            case coreTy of
              ITAp (ITAp arr pTy) sTy | arr == itArrow -> (pTy, sTy)
              _ -> internalError ("IConv.iConvE CConOutT coreTy: " ++ ppReadable coreTy)
        usedIds = S.fromList (map fst hdrBnds ++ map fst exBnds)
        rId = case [ v | v <- tmpTyVarIds, not (S.member v usedIds) ] of
                (v : _) -> v
                [] -> internalError "IConv.iConvE CConOutT: exhausted tmpTyVarIds"
        rTy = ITVar rId
        contFnTy = foldr (\(ev, ek) acc -> ITForAll ev ek acc) (payloadTy `itFun` rTy) exBnds
        outty = foldr (\(hv, hk) acc -> ITForAll hv hk acc)
                      (ITForAll rId IKStar (scrutTy `itFun` (contFnTy `itFun` rTy)))
                      hdrBnds
    in  ICon c (ICOut outty cti (Just (length exBnds)))
iConvE errh flags r env pvs (CApply (CTApply (CVar i) ts) (e:es)) | isField =
        let (ts1, ts2) = splitAt n (map (iConvT flags r) ts)
        in  iAps (IAps ie ts1 [iConvE errh flags r env pvs e]) ts2 (map (iConvE errh flags r env pvs) es)
  where ie = iConvVar flags r env i
        (isField, n) = case ie of
                        ICon _ (ICSel t _ _) -> (True, countForall t)
                        _ -> (False, 0)
iConvE errh flags r env pvs (CConT ti c es) =
        let (t, cti) = lookupConType flags ti c r
        in  iAps (ICon c (ICCon t cti)) [] (map (iConvE errh flags r env pvs) es)
-- Ccase
iConvE errh flags r env pvs (CStructT ct []) = con
  where con = iAPs ict itvs
        ict = ICon ti (ICTuple tupty [])
        tupty = foldr (\tv t -> ITForAll (tv_name tv) (iConvK $ tv_kind tv) t) it tvs
        it = normCEnvType env (iConvT flags r ct)
        tvs = tv ct
        itvs = map (normCEnvType env . iConvT flags r . TVar) tvs
        ti = fst $ splitITApCon it
iConvE errh flags r env pvs eee@(CStructT ct fs@((f,_):_)) =
 --trace (ppReadable (eee, map fst fs)) $
 --trace (ppReadable (map (\ (f,_) -> lookupSelType flags ti f r) fs)) $
 iAps con [] (map (iConvE errh flags r env pvs . snd) fs)
  where con = iAPs ict ts
        ict = ICon ti (ICTuple tupty (map fst fs))
        tupty = foldr (\ (v, k) t -> ITForAll v k t) (foldr itFun st fts) (zip vs ks)
        fts = map (\ (f,_) -> resType (iInst (lookupSelType flags ti f r) tvs)) fs
        (ti, ts) = splitITApCon (normCEnvType env (iConvT flags r ct))
        n = length ts
        vs = take n tmpTyVarIds
        tvs = map ITVar vs
        ks = getKs n fty
        fty = lookupSelType flags ti f r
        st = argType (iInst fty tvs)
-- Get rid of dictionary argument to primConcat & co
iConvE errh flags r env pvs (CApply (CTApply (CVar i) ts) (_: es))
    | (Just f) <- lookup i dropDicts =
        IAps f (map (iConvT flags r) ts) (map (iConvE errh flags r env pvs) es)
-- XXX should get rid of primSplitFst & primSplitSnd
iConvE errh flags r env pvs (CApply (CTApply (CVar sfst) [t1,t2,t3]) [_, e])
    | sfst == idPrimSplitFst =
        let k = iConvT flags r t1
            m = iConvT flags r t2
            n = iConvT flags r t3
        in  IAps (icSelect noPosition) [k, m, n] [iConvE errh flags r env pvs e]
iConvE errh flags r env pvs (CApply (CTApply (CVar ssnd) [t1,t2,t3]) [_, e])
    | ssnd == idPrimSplitSnd =
        let k = iConvT flags r t2
            m = mkNumConT 0
            n = iConvT flags r t3
        in  IAps (icSelect noPosition) [k, m, n] [iConvE errh flags r env pvs e]
iConvE errh flags r env pvs (CApply (CTApply (CVar splt) ts@[n, m, k]) es@[d, e])
    | splt == idPrimSplit =
        let fstE = CApply (CTApply (CVar idPrimSplitFst) ts) es
            sndE = CApply (CTApply (CVar idPrimSplitSnd) ts) es
            ct = TAp (TAp tPrimPair (TAp tBit n)) (TAp tBit m)
            e = CStructT ct [(idPrimFst, fstE), (idPrimSnd, sndE)]
        in  iConvE errh flags r env pvs e

iConvE errh flags r env pvs (CApply (CVar gn) [CVar name]) | gn == idPrimGetName =
  ICon gn (ICName { iConType = iConvT flags r tName, iName = name })

iConvE errh flags r env pvs (CAny pos uk) =
  internalError ("iConvE: CAny " ++ prPosition pos)
iConvE errh flags r env pvs (CAnyT pos uk t) =
  buildUndef flags r env pos uk (iConvT flags r t)

iConvE errh flags r env pvs (CVar i) = iConvVar flags r env i

iConvE errh flags r env pvs (CTaskApplyT (CVar taskid) t es) =
  let -- find unsimplified numeric types (e.g. SizeOf a)
      -- so that they can be carved out for the evaluator to fix
      badNumAps ap@(TAp f a) | kind ap == KNum = S.singleton ap
                             | otherwise = badNumAps f `S.union` badNumAps a
      badNumAps _ = S.empty
      badNums = S.toList (badNumAps t)

      -- fix the problem by passing in the bad numeric types
      -- as explicit type arguments (which requires rewriting the original type)
      numVarNames = take (length badNums) tmpTyNumIds
      numVarTypes = map cTVarNum numVarNames
      fixupMap = M.fromList (zip badNums numVarTypes)
      fixupType ap@(TAp f a) | Just ap' <- M.lookup ap fixupMap = ap'
                             | otherwise = TAp (fixupType f) (fixupType a)
      fixupType t0           = t0

      t_fix = fixupType t
      it_fix = foldr (\v t_n -> ITForAll v IKNum t_n) (iConvT flags r t_fix) numVarNames
      it_args = map (iConvT flags r) badNums in

     iAps (iConvTask r taskid it_fix) it_args (map (iConvE errh flags r env pvs) es)

iConvE errh flags r env pvs (CApply e es) =
  iAps (iConvE errh flags r env pvs e) [] (map (iConvE errh flags r env pvs) es)
iConvE errh flags r env pvs (CLitT t (CLiteral pos l)) =
  iConvLit l pos (iConvT flags r t)
-- iConvE errh flags r env pvs (CLit (CLiteral pos l@(LString s))) = iConvLit l pos (iConvT flags r tString)
-- CBinOp, CHasType, Cif, Csub
iConvE errh flags r env pvs (CTApply e ts) =
  iAPs (iConvE errh flags r env pvs e) (map (iConvT flags r) ts)
iConvE errh flags r env pvs (Crules sps rs) =
    let rs' = concatMap (flattenRules [] [] []) rs
        rs'' = map (iConvR errh flags r env pvs) rs'
        rs_final = foldr ieJoinR icNoRules rs''
        sps_final = iConvSchedulePragmas sps
    in  iAps icAddSchedPragmas [] [sps_final, rs_final]
iConvE errh flags r env pvs e@(CmoduleVerilogT ty name ui clks rst args meths sch ps) =
        let vinf = -- traces( "=== iConvE: " ++ show name ++ " " ++ show e ) $
                   mkVModInfo
                    (VName "???")
                    clks
                    rst
                    (map fst args)
                    meths sch ps
            es' = map (iConvE errh flags r env pvs . snd) args
            getMethodName (Method { vf_name = i }) = i
            getMethodName (Clock i) = i
            getMethodName (Reset i) = i
            getMethodName (Inout { vf_name = i }) = i
            tss = map (tail . itSplit . getMethodType flags r ti ts . getMethodName) meths
            ty' = iConvT flags r ty
            ty'' = case dropA es' ty' of
                     ITAp _ t -> t
                     _ -> internalError "IConv.iConvE CmoduleVerilogT: dropA result"
                where dropA [] t = t
                      dropA (_:es) (ITAp _ t) = dropA es t
                      dropA _ _ = internalError "IConv.iConvE.dropA"
            (ti, ts) = splitITApCon ty''
            name' = iConvE errh flags r env pvs name
        in  iAps (ICon (dummyId (getPosition e))
                     (ICVerilog { iConType = itString `itFun` ty',
                                  isUserImport = ui,
                                  vInfo = vinf,
                                  vMethTs = tss })) [] (name' : es')

iConvE errh flags r enc pvs e@(CForeignFuncCT i prim_ty) =
    let name = getIdString i
        ty' = iConvT flags r prim_ty
    in  ICon i (ICForeign ty' name True Nothing Nothing)

iConvE errh flags r env pvs (Cattributes pps) =
    ICon (dummyId (getPosition (map fst pps)))
         (ICAttrib { iConType = iConvT flags r tAttributes, iAttributes = pps })
iConvE errh flags r env pvs e = internalError ("IConv.iConvE:" ++ ppReadable e)

getMethodType :: Flags -> SymTab -> Id -> [IType] -> Id -> IType
getMethodType flags r ti ts m = iInst selty ts
  where sel = iConvField flags r ti m
        selty = case sel of
                  (ICon _ (ICSel t _ _)) -> t
                  _ -> internalError "IConv.getMethodType: selty"

iConvR :: ErrorHandle -> Flags -> SymTab -> CEnv a ->
          IPVars a -> CRule -> IExpr a
iConvR errh flags r env pvs rule@(CRule rps i qs a) =
    let (p, bindFn, env') = iConvQs errh flags r env pvs qs
        a' = bindFn $ iConvE errh flags r env' pvs a
        s = case i of Nothing -> iMkStringAt (getPosition rule) ""
                      Just i -> iConvE errh flags r env pvs i
        eas = iConvRulePragmas rps
    in  iAps icRule [] [s, eas, p, a']
iConvR errh flags r env pvs rule =
    internalError ("IConv.iConvR: nested rule: " ++ show rule)

iConvRulePragmas :: [RulePragma] -> IExpr a
iConvRulePragmas as = ICon (dummyId noPosition) (ICRuleAssert { iConType = itBit0, iAsserts = as })

iConvSchedulePragmas :: [CSchedulePragma] -> IExpr a
iConvSchedulePragmas sps = ICon (dummyId noPosition) (ICSchedPragmas { iConType = itSchedPragma, iPragmas = sps })

flattenRules :: [RulePragma] -> [Maybe CExpr] -> [CQual] -> CRule -> [CRule]
flattenRules rps is qs (CRuleNest rps' i qs' rs) =
    concatMap (flattenRules (rps `union` rps') (i:is) (qs++qs')) rs
flattenRules rps is qs (CRule rps' l qs' a) =
    [CRule (rps `union` rps') (joinRuleIds (catMaybes (l:is))) (qs++qs') a]

joinRuleIds :: [CExpr] -> Maybe CExpr
joinRuleIds [] = Nothing
joinRuleIds is =
    Just (foldr1 (\ i1 i2 -> ruleStrConcat i2 (ruleStrConcat str_ i1)) is)

-- use idPrimStringConcatAt so that the expression has a good position.
-- for rules, the best position is the second string, since it's the most
-- specific to the rule
ruleStrConcat :: CExpr -> CExpr -> CExpr
ruleStrConcat e1 e2 =
    let pos = getPosition e2
    in  cVApply (idPrimStringConcatAt pos) [e1, e2]

str_ :: CExpr
str_ = CLitT tString (CLiteral noPosition (LString "_"))

dropDicts :: [(Id, IExpr a)]
dropDicts = [(idPrimConcat, icPrimConcat),
             (idPrimZeroExt, icPrimZeroExt),
             (idPrimSignExt, icPrimSignExt),
             (idPrimTrunc, icPrimTrunc),
             (idPrimMul, icPrimMul)]

iConvLit :: Literal -> Position -> IType -> IExpr a
iConvLit (LInt i) pos t = ICon (setIdPosition pos idIntLit) (ICInt { iConType = t, iVal = i })
iConvLit (LReal r) pos t = ICon (setIdPosition pos idRealLit) (ICReal { iConType = t, iReal = r })
iConvLit (LString s) pos t = iMkStringAt pos s
iConvLit (LChar c) pos t = iMkCharAt pos c
iConvLit LPosition pos t = iMkPosition pos

-- converts implicit field extract functions to bit select.
iConvField :: Flags -> SymTab -> Id -> Id -> IExpr a
iConvField flags r ti i =
    case findType r ti of
      Just (TypeInfo _ _ _ (TIstruct _ fs) _) ->
          --trace ("iConvField " ++ ppReadable (i, ti, fs, elemIndex i fs)) $
          --trace ("iConvField " ++ ppReadable (i, lookupSelType flags ti i r)) $
          let fieldnum = fromJustOrErr "iConvField" (findIndex (qualEq i) fs)
          in  ICon i (ICSel (lookupSelType flags ti i r) (toInteger fieldnum) (toInteger (length fs)))
      tyi -> internalError ("iConvField: " ++ ppReadable (i, ti, tyi))

{-
--- XXX not very efficient
iTypeFieldTypeArity :: SymTab -> Id -> Id -> Int
iTypeFieldTypeArity r ti c =
        case findField r c of
        Just xs -> case [ n | (FieldInfo { fi_id = ti', fi_arity = n }) <- xs,
                              ti == ti'] of [n] -> n
        Nothing -> internalError ("iTypeFieldTypeArity: " ++ ppString c)
-}

lookupConType :: Flags -> Id -> Id -> SymTab -> (IType, ConTagInfo)
lookupConType flags ti c r =
        case findCon r c of
        Just xs -> let convs = [(iConvSc flags r sc, ci_taginfo ci)
                                | ci@ConInfo { ci_assump = (_ :>: sc) } <- xs,
                                qualEq ti (ci_id ci)]
                   in  case convs of
                       [x] -> x
                       _  -> internalError ("IConv.lookupConType: convs: " ++
                                            show convs)
        Nothing -> internalError ("lookupConType: " ++ ppString c)

lookupSelType :: Flags -> Id -> Id -> SymTab -> IType
lookupSelType flags ti c r =
        case findField r c of
        Just xs ->
            let scns = [(sc, n) | (FieldInfo { fi_id = ti',
                                               fi_arity = n,
                                               fi_assump = (_ :>: sc) }) <- xs,
                                  qualEq ti ti']
            in  case scns of
                        [(sc, n)] ->
                                --trace ("lookupSelType " ++ ppReadable (ti, c, n, iConvSc flags r sc)) $
                                moveForAll n ti (iConvSc flags r sc)
                        ys -> internalError ("lookupSelType: " ++ ppString (xs, (ti, c), ys))
        Nothing -> internalError ("lookupSelType: " ++ ppString c)

iConvSc :: Flags -> SymTab -> Scheme -> IType
iConvSc flags r (Forall ks qt) =
    foldr (uncurry ITForAll) (iConvT flags r (inst ts (qualToType qt))) (zip vs (map iConvK ks))
  where vs = tmpTyVarIds
        ts = zipWith cTVarKind vs ks
--iConvSc r t = internalError ("iConvSc: " ++ ppReadable t)

-- Turn a field (selector) type back to its true type
moveForAll :: Int -> Id -> IType -> IType
moveForAll 0 ti t =
        let (s, t') = find t
            find (ITAp (ITAp fn tia) t) | fn == itArrow && isTI tia = (tia, t)
            find (ITAp f a) = (tia, ITAp f a') where (tia, a') = find a
            find (ITForAll i k t) = (tia, ITForAll i k t') where (tia, t') = find t
            find t = internalError ("moveForAll.find " ++ ppReadable (ti, t))
            isTI (ITCon i _ _) = qualEq i ti
            isTI (ITAp f _) = isTI f
            isTI t = internalError ("moveForAll.isTI " ++ ppReadable (ti, t))
            --isTI _ = False
        in  itFun s t'
moveForAll n ti (ITForAll i k t) = ITForAll i k (moveForAll (n-1) ti t)
moveForAll n ti t = internalError ("moveForAll: " ++ ppReadable (n, ti, t))

---------

{-
splitCTAp :: CType -> (Id, [CType])
splitCTAp (TAp f a) = (c, a:as) where (c, as) = splitCTAp f
splitCTAp (TCon (TyCon i _ _)) = (i, [])
splitCTAp t = internalError ("splitCTAp " ++ ppReadable t)

getTFields :: CType -> [Id]
getTFields (TAp f _) = getTFields f
getTFields (TCon (TyCon _ _ (TIstruct _ fs))) = fs
getTFields t = internalError ("getTFields " ++ ppReadable t)
-}

splitITApCon :: IType -> (Id, [IType])
splitITApCon t = case (splitITAp t) of
                   (ITCon i _ _, as) -> (i, as)
                   _ -> internalError ("splitITApCon " ++ ppReadable t)

-- Get first argument to a (possibly quantified) function
argType :: IType -> IType
argType (ITAp (ITAp arr a) _) | arr == itArrow = a
argType (ITForAll _ _ t) = argType t        -- A hack...
argType t = internalError ("argType: " ++ ppReadable t)

-- Drop first argument to a (possibly quantified) function
resType :: IType -> IType
resType (ITAp (ITAp arr _) r) | arr == itArrow = r
resType (ITForAll i k t) = ITForAll i k (resType t) -- A hack...
resType t = internalError ("resType: " ++ ppReadable t)

iInst :: IType -> [IType] -> IType
iInst t [] = t
iInst (ITForAll i _ r) (t:ts) = iInst (tSubst i t r) ts
iInst t ts = internalError ("iInst: " ++ ppReadable (t, ts))

underForAll :: IType -> Int -> (IType -> IType) -> IType
underForAll t 0 f = f t
underForAll (ITForAll i k t) n f = ITForAll i k (underForAll t (n-1) f)
underForAll itype _ _ = internalError ("IConv.underForAll: " ++ show itype)

getKs :: Int -> IType -> [IKind]
getKs 0 _ = []
getKs n (ITForAll _ k t) = k : getKs (n-1) t
getKs _ itype = internalError ("IConv.getKs: " ++ show itype)

countForall :: IType -> Int
countForall (ITForAll _ _ t) = 1 + countForall t
countForall _ = 0

------

iLetSimp :: Id -> IType -> IExpr a -> IExpr a -> IExpr a
iLetSimp i _ e@(IVar _) b | not (isKeepId i) = eSubst i e b
{-
iLetSimp i t e b | onlyIAP b = iTypeBeta (eSubst i e b)
  where iTypeBeta (IAps f [t] []) = ap (iTypeBeta f) t
          where ap (ILAM i _ e) t = iTypeBeta (etSubst i t e)
                ap f t = iAP f t
        iTypeBeta (IAps f (t:ts) []) = iTypeBeta (IAps (iTypeBeta (IAps f [t] [])) ts [])
        iTypeBeta e = e
        onlyIAP (IAps e _ []) = onlyIAP e
        onlyIAP (IVar _) = True
        onlyIAP _ = False
-}
iLetSimp i t e b = iLet i t e b

---

buildUndef :: Flags -> SymTab -> CEnv a ->
              Position -> UndefKind -> IType -> IExpr a
buildUndef flags r env pos kind t =
    IAps p [t] [iMkPosition pos, iuKindToExpr kind]
  where p = iConvVar flags r env idBuildUndef

-- use the scrutinee's position to build the undefined value on a no-match
buildUndefNoMatchPos :: Flags -> SymTab -> CEnv a ->
                        (IExpr a, IType) -> IType -> IExpr a
buildUndefNoMatchPos flags r env (e, t_e) t =
    IAps bu [t] [IAps gp [t_e] [e], iuNoMatchExpr]
  where bu = iConvVar flags r env idBuildUndef
        gp = ICon idPrimGetEvalPosition (ICPrim itPrimGetPosition PrimGetEvalPosition)

uncurry3 :: (a -> b -> c -> d) -> (a, b, c) -> d
uncurry3 f ~(x, y, z) = f x y z
