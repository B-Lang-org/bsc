module DisjointTest(
                    DisjointTestState,
                    initDisjointTestState,
                    addADefToDisjointTestState,
                    checkDisjointExpr,
                    checkDisjointExprWithCtx,
                    genDisjointSet,
                    traceExprCounts,
                    RuleDisjointTest
                   ) where

import qualified Data.Set as S
import qualified Data.Map as M
import Control.Monad(foldM, when)
import Data.List (genericIndex, foldl')

import Util(ordPair)

import Error(ErrorHandle, internalError)
import Pretty
import PPrint(PPrint(..), ppReadable)

import Flags
import ASyntax
import ASyntaxUtil(AExprs(..))
import Pragma

import VModInfo(VModInfo)
import AExpr2Util(getMethodOutputPorts)
--import Debug.Trace(trace)

import qualified AExpr2STP as STP
         (SState, initSState, addADefToSState,
          checkDisjointRulePair, checkDisjointExpr,
          checkDisjointExprWithCtx)
import qualified AExpr2Yices as Yices
         (YState, initYState, addADefToYState,
          convertRulePair, decideRulePairs, rulePairVerdict, YTerm,
          checkDisjointExpr, checkDisjointExprWithCtx,
          traceWitness, traceExprCounts)

-- -------------------------

type RuleDisjointTest = ARuleId -> ARuleId -> Bool

-- A single data type for either of the disjoint-testing state
data DisjointTestState = DTS_Yices DSupportMap Yices.YState
                       | DTS_STP   DSupportMap STP.SState

-- -------------------------

initDisjointTestState ::
    String -> ErrorHandle -> Flags ->
    [ADef] -> [AVInst] -> [(ARuleId, [AExpr], Maybe ARuleId)] ->
    IO DisjointTestState
initDisjointTestState str errh flags ds avis rs = do
    let supportMap = buildSupportMap ds avis rs
    case (satBackend flags) of
      SAT_Yices -> do
          yices_state <- Yices.initYState str flags True ds avis rs
          return (DTS_Yices supportMap yices_state)
      SAT_STP -> do
          stp_state <- STP.initSState str flags True ds avis rs
          return (DTS_STP supportMap stp_state)


addADefToDisjointTestState :: DisjointTestState -> [ADef] ->
                              IO DisjointTestState
addADefToDisjointTestState (DTS_Yices m yices_state) ds = do
    yices_state' <- Yices.addADefToYState yices_state ds
    return (DTS_Yices m yices_state')
addADefToDisjointTestState (DTS_STP m stp_state) ds = do
    stp_state' <- STP.addADefToSState stp_state ds
    return (DTS_STP m stp_state')

-- -------------------------

checkDisjointExpr :: DisjointTestState -> AExpr -> AExpr ->
                     IO (Maybe Bool, DisjointTestState)
checkDisjointExpr (DTS_Yices m yices_state) e1 e2 = do
    (res, yices_state') <- Yices.checkDisjointExpr yices_state e1 e2
    return (res, DTS_Yices m yices_state')
checkDisjointExpr (DTS_STP m stp_state) e1 e2 = do
    (res, stp_state') <- STP.checkDisjointExpr stp_state e1 e2
    return (res, DTS_STP m stp_state')

-- When testing conditions on methods inside one rule (or two rules),
-- we also want to consider the predicates of the rules; the conditions
-- on the methods might not be disjoint, but are disjoint when the rule
-- condition is True.
--
-- XXX We assume that it's easier to test without the predicates first,
-- XXX then test again if that reports not-disjoint.
--
-- XXX For tests within the same rule, might it be cheaper to assert
-- XXX the predicate once?  Particularly if this function is being
-- XXX called many times for the same rule?
--
-- XXX This function could take the rule Ids as arguments, and look up
-- XXX the predicate from the state.
--
checkDisjointExprWithCtx ::
    DisjointTestState -> AExpr -> AExpr -> AExpr -> AExpr ->
    IO (Maybe Bool, DisjointTestState)
checkDisjointExprWithCtx dts ctx1 ctx2 e1 e2
    -- With at most one term on each side, ask the pair check: it shares the
    -- memo of the rule-level tests.
    | isTrue e1 && isTrue e2 = checkDisjointExpr dts ctx1 ctx2
    | otherwise = do
        (res, dts') <- checkDisjointExpr dts e1 e2
        case res of
          Just True -> return (res, dts')
          _ | isTrue ctx1 && isTrue ctx2 -> return (res, dts')
            | isTrue ctx1 && isTrue e2 -> checkDisjointExpr dts' e1 ctx2
            | isTrue e1 && isTrue ctx2 -> checkDisjointExpr dts' ctx1 e2
            | otherwise -> checkDisjointExprCtx dts' ctx1 ctx2 e1 e2

checkDisjointExprCtx :: DisjointTestState -> AExpr -> AExpr ->
                        AExpr -> AExpr ->
                        IO (Maybe Bool, DisjointTestState)
checkDisjointExprCtx (DTS_Yices m yices_state) ctx1 ctx2 e1 e2 = do
    (res, yices_state') <-
        Yices.checkDisjointExprWithCtx yices_state ctx1 ctx2 e1 e2
    return (res, DTS_Yices m yices_state')
checkDisjointExprCtx (DTS_STP m stp_state) ctx1 ctx2 e1 e2 = do
    (res, stp_state') <-
        STP.checkDisjointExprWithCtx stp_state ctx1 ctx2 e1 e2
    return (res, DTS_STP m stp_state')

traceExprCounts :: String -> DisjointTestState -> DisjointTestState -> IO ()
traceExprCounts site s0 s1 =
    when Yices.traceWitness $
      case (s0, s1) of
        (DTS_Yices _ y0, DTS_Yices _ y1) -> Yices.traceExprCounts site y0 y1
        _ -> return ()

-- -------------------------

-- The caller provides the list of rule pairs to test.  Pairs not in the
-- list are simply absent from the resulting set (i.e. not proven disjoint),
-- so the caller must include every pair whose verdict can be consulted.
genDisjointSet :: DisjointTestState -> [(ARuleId, ARuleId)] -> [ASchedulePragma] ->
                  IO (S.Set (ARuleId, ARuleId), DisjointTestState)
genDisjointSet dt_state rulePairs pragmas = do
  let me_state = makeMETest pragmas

      addResult :: S.Set (ARuleId, ARuleId) -> (ARuleId, ARuleId) -> Maybe Bool -> S.Set (ARuleId, ARuleId)
      addResult rset (r1,r2) (Just True) = S.insert (r1,r2) (S.insert (r2,r1) rset)
      addResult rset _ _                 = rset

      foldFn (rset, pend, st) p =
          case (checkMERulePair me_state p) of
            res@(Just _) -> let rset' = addResult rset p res
                            in  rset' `seq` return (rset', pend, st)
            _ -> do
                  (res, st') <- convertRulePairTop st p
                  case res of
                    Left r -> let rset' = addResult rset p r
                              in  rset' `seq` return (rset', pend, st')
                    Right ts -> return (rset, (p, ts):pend, st')

  (res0, pending, dt_state1) <- foldM foldFn (S.empty, [], dt_state) rulePairs

  case dt_state1 of
    DTS_Yices m ys | not (null pending) -> do
        ys' <- Yices.decideRulePairs ys
        let res = foldl' (\ rset (p, ts) ->
                              addResult rset p (Yices.rulePairVerdict ys' ts))
                         res0 pending
        -- forced here, so that the result does not keep the list of pairs
        res `seq` return (res, DTS_Yices m ys')
    _ -> return (res0, dt_state1)


supportIntersects :: DSupportMap -> (ARuleId, ARuleId) -> Bool
supportIntersects m (r1, r2) = S.null $ S.intersection s1 s2
    where s1 = lookupSupport m r1
          s2 = lookupSupport m r2


-- The result of a rule pair (Left) or, with the Yices backend, its
-- converted conditions, which decideRulePairs decides with those of the
-- other pairs (Right).
convertRulePairTop :: DisjointTestState -> (ARuleId, ARuleId) ->
                      IO (Either (Maybe Bool) (Yices.YTerm, Yices.YTerm),
                          DisjointTestState)
convertRulePairTop s p
  -- supportIntersects holds when the two conditions share no variable, and
  -- then the pair is not disjoint
  | supportIntersects (getSupportMap s) p = return (Left (Just False), s)
convertRulePairTop (DTS_Yices m yices_state) p = do
    (res, yices_state') <- Yices.convertRulePair yices_state p
    return (res, DTS_Yices m yices_state')
convertRulePairTop (DTS_STP m stp_state) p = do
    (res, stp_state') <- STP.checkDisjointRulePair stp_state p
    return (Left res, DTS_STP m stp_state')

-- -------------------------

type MEMap  = M.Map ARuleId [Integer] -- map rid to a list of me sets
type METest = M.Map (Integer,Integer) (Maybe Bool)


checkMERulePair :: (MEMap, METest) -> (ARuleId,ARuleId) -> Maybe Bool
checkMERulePair (me_map, me_test) (rule1,rule2) =
  case (M.lookup rule1 me_map, M.lookup rule2 me_map) of
          (Just nums1, Just nums2) -> checkMEPairs me_test nums1 nums2
          _                        -> Nothing

checkMEPairs :: METest -> [Integer] -> [Integer] -> Maybe Bool
checkMEPairs me_test [] _  = Nothing
checkMEPairs me_test _  [] = Nothing
checkMEPairs me_test (num1:rest) nums2 =
      let fn [] = Nothing
          fn (num2:rest) = case (M.lookup (ordPair (num1, num2)) me_test) of
                             (Just res) -> res
                             _          -> fn rest
      in  case (fn nums2) of
            (Just y) -> (Just y)
            _        -> checkMEPairs me_test rest nums2


makeMETest :: [ASchedulePragma] -> (MEMap, METest)
makeMETest spms = fst $ foldl addMESPM ((M.empty, M.empty), 0) spms

addMESPM :: ((MEMap, METest), Integer) -> ASchedulePragma ->
            ((MEMap, METest), Integer)
addMESPM s (SPMutuallyExclusive ids) = addMEIds s ids
addMESPM s _ = s

addMEIds :: ((MEMap, METest), Integer) -> [[ARuleId]] ->
            ((MEMap, METest), Integer)
addMEIds s idss =
  let -- XXX this is also in ASchedule
      mkMEPairs [] = []
      mkMEPairs ([]:rest) = mkMEPairs rest
      mkMEPairs (ids:rest) = [(ids, r) | r <- rest] ++ (mkMEPairs rest)

      addMEPair (ids0, ids1) ((me_map, me_test), num) =
          let me_map1 = foldl (addMEId num) me_map ids0
              me_map2 = foldl (addMEId (num+1)) me_map1 ids1
              me_test1 = M.insert (num, num+1) (Just True) me_test
          in  ((me_map2, me_test1), num+2)
  in
      foldr addMEPair s (mkMEPairs idss)

addMEId :: Integer -> MEMap -> ARuleId -> MEMap
addMEId num me_map id = do
  case (M.lookup id me_map) of
      Just nums -> M.insert id (num:nums) me_map
      Nothing   -> M.insert id [num]      me_map

-- -------------------------
-- Disjoint testing can be avoided if there is no overlap i the logic cones of each rule,
-- that is f(as) == 1 and g(bs) == 1 can be satisfied if set as /= set bs
-- we build a map containing the support set (as, bs) for each Aid,  rule
type DSupportMap =  M.Map AId (S.Set ASupport)
data ASupport = DMethod AId AId -- state port
                | DLeaf AId
                | DDef ADef AId
                | DClkGate AId AId
                | DTask AId
                deriving (Show, Eq, Ord)


isLeafDef :: ASupport -> Bool
isLeafDef (DMethod _ _)  = True
isLeafDef (DLeaf _)      = True
isLeafDef (DClkGate _ _) = True
isLeafDef (DTask _)      = True
isLeafDef (DDef _ _)     = False

lookupSupport :: DSupportMap -> AId -> (S.Set ASupport)
lookupSupport m d = M.findWithDefault err d m
    where err = error $ "DisjointTests findSupport, bad lookup: " ++ show d
                ++ "\n" ++ show m

buildSupportMap :: [ADef] -> [AVInst] -> [(ARuleId, [AExpr], Maybe ARuleId)] -> DSupportMap
buildSupportMap adefs avis rs = --trace ("XXX support map:" ++ ppReadable res) $
                                res
  where
    res = foldl generator M.empty [(id,es) | (id,es,_) <- rs]
    --
    idToDef:: M.Map AId ADef
    idToDef     = M.fromList [ (id, def) | def@(ADef id _ _ _) <- adefs]
    err i = error $ "DisjointTest::buildSupportMap Invalid lookup in idtodefmap: " ++ show i ++ "\n" ++ show idToDef
    --
    portMap :: M.Map AId VModInfo
    portMap = M.fromList [(avi_vname avi, avi_vmi avi) | avi <- avis]
    --
    generator :: (AExprs a) => DSupportMap -> (AId,a) -> DSupportMap
    generator m (id, es) | M.member id m = m
                         | otherwise = m''
      where
        fanins = findAExprs findSupport es
        faninIds = [ id | (DDef def id) <- fanins]
        m' = foldl generator m [ (id,def) | (DDef def id) <- fanins]
        --
        localSupports = S.fromList $ filter isLeafDef fanins
        childSupports = S.unions $ map (lookupSupport m') faninIds
        m'' = M.insert id (localSupports `S.union` childSupports) m'
    --
    findSupport                                          :: AExpr -> [ASupport]
    findSupport e@(ASDef _ i)                            = [DDef def i]
        where def = M.findWithDefault (err i) i idToDef
    findSupport e@(APrim { ae_args = es})                = findAExprs findSupport es
    findSupport e@(AMethCall {ae_args = es})             =
      case getMethodOutputPorts portMap (ae_objid e) (ameth_id e) of
        [vlogport] -> findAExprs findSupport es ++ [DMethod (ae_objid e) vlogport]
        ports -> internalError ("buildSupportMap: unexpected output ports: "
                                ++ ppReadable (ae_objid e, ameth_id e, ports))
    findSupport e@(AMethValue {})                        =
      case getMethodOutputPorts portMap (ae_objid e) (ameth_id e) of
        [vlogport] -> [DMethod (ae_objid e) vlogport]
        ports -> internalError ("buildSupportMap: unexpected output ports: "
                                ++ ppReadable (ae_objid e, ameth_id e, ports))
    findSupport (ATupleSel _ e@(AMethCall {ae_args = es}) idx) =
        findAExprs findSupport es ++ [DMethod (ae_objid e) vlogport]
        where
          ports = getMethodOutputPorts portMap (ae_objid e) (ameth_id e)
          vlogport = genericIndex ports (idx - 1)
    findSupport (ATupleSel _ e@(AMethValue {}) idx) =
        [DMethod (ae_objid e) vlogport]
        where
          ports = getMethodOutputPorts portMap (ae_objid e) (ameth_id e)
          vlogport = genericIndex ports (idx - 1)
    findSupport e@(ANoInlineFunCall{ ae_args = es})      = findAExprs findSupport es
    findSupport e@(ATaskValue {ae_objid=id})             = [DTask id]
    findSupport e@(ASPort {ae_objid = id})               = [DLeaf id]
    findSupport e@(ASParam {ae_objid = id})              = [DLeaf id]
    findSupport e@(ASInout {ae_expi = aio})              = findAExprs findSupport wires
        where wires = ainout_wire aio
    findSupport e@(AMGate {ae_objid = id, ae_clkid=clk}) = [DClkGate id clk]
    findSupport _                                        = []

-- -------------------------
getSupportMap :: DisjointTestState -> DSupportMap
getSupportMap (DTS_Yices m _) = m
getSupportMap (DTS_STP m _)   = m


instance PPrint ASupport where
    pPrint d _ (DMethod i m) = parens $ text "DMethod" <+> pPrint d 0 (i,m)
    pPrint d _ (DLeaf   i)   = parens $ text "DLeaf" <+> pPrint d 0 i
    pPrint d _ (DDef _ i)    = parens $ text "DDef" <+> pPrint d 0 i
    pPrint d _ (DClkGate m c) = parens $ text "DClkGate" <+> pPrint d 0 (m,c)
    pPrint d _ (DTask i)    = parens $ text "DTask" <+> pPrint d 0 i
