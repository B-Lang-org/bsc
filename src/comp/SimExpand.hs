{-# LANGUAGE CPP #-}
module SimExpand ( simExpand, simExpandSched, simCheckPackage, instantiateTemplates ) where

import Data.Maybe (isNothing, isJust, catMaybes, mapMaybe, maybeToList,
                   fromMaybe, listToMaybe)
import Data.List (partition, union, nub, sort, sortBy, delete, intercalate)
import qualified Data.List as L
import Data.Bits (shiftL, testBit)
import Data.Either (partitionEithers)
import Data.Sequence (Seq, ViewL(..), (|>))
import qualified Data.Sequence as Seq
import Control.Exception (evaluate)
import Control.Monad (when, unless, guard, msum, foldM {-, mapM_ -})
import Control.Monad.State (runState, get, put)
import Debug.Trace
import qualified Data.Map as M
import qualified Data.Set as S

import IOUtil(progArgs)
import Error (internalError, EMsg, ErrMsg(..), ErrorHandle, bsError,
              convExceptTToIO)
import Position (Position, noPosition, getPosition)
import PPrint
import Flags
import FStringCompat(mkFString)
import Backend
import IntLit (IntLit(..), ilValue, ilDec, ilSizedHex, ilBin)
import IntegerUtil (aaaa)
import Prim (PrimOp(..))

import PreStrings (sSigned, sUnsigned)
import PreIds (idDefaultClock, idDefaultReset)
import Id (IdProp(IdP_keepEvenUnused), mkId, hasIdProp, isKeepId, isFire,
           setSignedId, getIdString, getIdFString, unQualId, isRdyId,
           getIdBaseString, getIdQualString, setIdQualString, emptyId,
           mkIdTempReturn)
import VModInfo
import Wires(WireProps(..), ClockDomain)
import Pragma(PProp(..), isAlwaysEn, isEnWhenRdy, RulePragma(..))
import APrims(evalPrim, getOpSizes)
import ASyntax
import ASyntaxUtil(aSubst, aVars, findAExprs, exprFold, argInputPorts, mapAExprs,
                   aType, aTypeSizes, isNonZeroSizedAType, clog2FunName,
                   findATypes, mapATypes, substATypeSizes,
                   aExprSubExprs, traverseAExprChildren, mapAExprChildren,
                   mapAActions, bfsReach, tsortADefs,
                   isCanonicalBitLit, maskToWidth, mkSizedLit)
import AScheduleInfo
import AUses(MethodId(..))
import ISyntax(fTVars)
import ProofObligation(ProofObligation(..))
import Params(isConstAExpr, isConstOp)
import SimPackage
import SimPrimitiveModules(getPrimDomainInfo, checkBluesimPrimitives, isPrimitiveModule)
import SimCCBlock(SimCCBlock(..), primBlocks)
import SchedInfo (methodConflictInfo, sSB)
import ABin (ABin(..), ABinModInfo(..))
import ABinUtil(HierMap, ABinMap,
                getABIHierarchy, hierMapToInstModMap, assertNoSchedErr)
import SimDomainInfo

import SCC (tsort)

import Util (headOrErr, fromJustOrErr, map_insertManyWith, allPairs,
             stableOrdNub, mapFst, mapSnd, log2)
import GraphUtil(extractOneCycle_map, reverseMap)

-- ===============
-- Traces

trace_mergesched, trace_bs_mcd :: Bool
trace_mergesched = "-trace-mergesched" `elem` progArgs
trace_bs_mcd = "-trace-bs-mcd" `elem` progArgs


-- ===============

-- topname: the top module of the design
-- fabis: the name of each .ba file paired with its contents
--        (file + abi = fabi)
--        the filename is kept for reporting errors to the user
simExpand :: ErrorHandle -> Flags -> String -> [(String, ABin)] -> IO SimSystem
simExpand errh flags topname fabis = do
    -- get the names of the primitives
    -- (to put in the list of mods we don't need .ba for)
    let prim_names = map sb_name primBlocks

    (topmodId, hiermap, instmap, ffuncmap, filemap, _, emodinfos_used_by_name)
        <- convExceptTToIO errh $
           getABIHierarchy errh (verbose flags) (ifcPath flags) (Just Bluesim)
                           prim_names topname fabis

    modinfos_used_by_name <- convExceptTToIO errh $
                             assertNoSchedErr emodinfos_used_by_name

    -- reject top-level modules with always_enabled ifc, if generating
    -- a Bluesim executable
    let topModInfo =
           case (lookup (getIdString topmodId) modinfos_used_by_name) of
               Just (mi,_) -> mi
               Nothing     -> internalError ("simExpand: topmodId not found")
    when ((not (genSysC flags)) && (hasEnabledMethod topModInfo)) $
        bsError errh [(noPosition, EBSimEnablePragma)]

    -- reject top-level modules with uninstantiated size parameters in Bluesim/SystemC
    let top_size_params = apkg_size_params (abmi_apkg topModInfo)
    when (not (null top_size_params)) $
        bsError errh [(getPosition (apkg_name (abmi_apkg topModInfo)),
                       ESizePolyUnsupported
                         "Bluesim top-level simulation"
                         (map getIdBaseString top_size_params)
                         "Instantiate the module at concrete sizes inside a non-parameterized top-level module.")]

    -- reject top-level modules with arguments or params in Bluesim or SystemC
    let (top_args, top_params) = getArgsAndParams topModInfo
    if (genSysC flags)
     then when ((not (null top_args)) || (not (null top_params))) $
               bsError errh [(noPosition, EBSimTopLevelArgOrParam True (top_args ++ top_params))]
     else when ((not (null top_args)) || (not (null top_params))) $
               bsError errh [(noPosition, EBSimTopLevelArgOrParam False (top_args ++ top_params))]

    (modinfos_used_by_name', hiermap', instmap', filemap', spec_origins)
        <- instantiateTemplates errh topname hiermap instmap filemap modinfos_used_by_name

    simpkgs <- mapM (\(nm, av) -> simExpandABin errh flags (M.lookup nm spec_origins) av)
                    modinfos_used_by_name'
    let pkg_map = M.fromList (map (\p -> (sp_name p,p)) simpkgs)

    -- record default clock and reset for top module
    let def_clk = msum $ [ lookup idDefaultClock xs
                         | (PPclock_osc xs) <- (abmi_pps topModInfo)
                         ] ++
                         [Just "CLK"]
        top_clk = do x <- def_clk
                     guard (not (null x))
                     return x
        def_rst = msum $ [ lookup idDefaultReset xs
                         | (PPreset_port xs) <- (abmi_pps topModInfo)
                         ] ++
                         [Just "RSTN"]
        top_rst = do x <- def_rst
                     guard (not (null x))
                     return x

    simscheds <- simExpandSched modinfos_used_by_name' hiermap' instmap' topname

    return $ SimSystem { ssys_packages    = pkg_map
                       , ssys_schedules   = simscheds
                       , ssys_top         = topmodId
                       , ssys_instmap     = instmap'
                       , ssys_ffuncmap    = ffuncmap
                       , ssys_filemap     = filemap'
                       , ssys_default_clk = top_clk
                       , ssys_default_rst = top_rst
                       }

-- ===============

simExpandABin :: ErrorHandle -> Flags -> Maybe (String, [(String, Integer)]) -> (ABinModInfo,String) -> IO SimPackage
simExpandABin errh flags mspec (abi,ver) = do
    let
        -- we will update the apkg, so name this as the initial value
        apkg0 = abmi_apkg abi

    when (trace_bs_mcd) $ do
        traceM ("domains = " ++ ppReadable (apkg_clock_domains apkg0))
        traceM ("resets = " ++ ppReadable (apkg_reset_list apkg0))
        let inst_tuples =
                [ (avi_vname avi, getInstArgs avi)
                    | avi <- apkg_state_instances apkg0 ]
        traceM ("insts = " ++ ppReadable inst_tuples)
        let rule_tuples =
                [ (arule_id r, arule_wprops r) | r <- apkg_rules apkg0 ]
        traceM ("rules = " ++ ppReadable rule_tuples)

    -- ----------
    -- Check the package for features not supported by Bluesim
    -- and do any necessary changes (such as inlining module arg exprs)

    -- We already did this prior to generating .ba, but we do it again
    -- here to be sure.

    -- Checks include:

    -- - Inout is not allowed in the ifc or as arguments

    -- - unsupported primitives (MCD, for example)

    -- - module arg exprs
    --
    -- Bluesim can only handle module instantiation arguments which
    -- are static.  VArgInfo distinguishes between Param and Port,
    -- but Bluesim has to treat everything as a Param.
    -- Check here that the values to Port are also constant expressions.
    --
    -- However, isConstAExpr expects all defs to be inlined.
    -- During elaboration, iParams only inlines for Param exprs.
    -- Bluesim needs this inlining to be done for Port too.

    apkg1 <- simCheckPackage errh True apkg0

    -- ----------
    -- Make sure that all ActionValue method return values use a
    -- temporary def.  This is required for the sorting which
    -- ensures that method calls occur in schedule order within an
    -- ActionValue method (see SimMakeCBlocks.hs::tsortActionsAndDefs).
    -- We also lift any method return of a foreign function result,
    -- because that is required for handling of imported function calls.
    let apkg = makeMethodTemps apkg1

    let
        -- ----------
        -- package fields

        -- these we will update, so name indicates they are the initial values
        defs0  = apkg_local_defs apkg

        -- ----------
        -- Remove $signed and $unsigned calls
        -- Sign information is preserved in IdP_signed prop on the ADef's Id
        removeSignCasts def@(ADef id ty (AFunCall _ _ name _ [arg]) props) =
            if (name == sSigned) || (name == sUnsigned)
            then ADef (setSignedId id) ty arg props
            else def
        removeSignCasts def = def

        defs1 = map removeSignCasts defs0

    -- ----------
    -- convert noinline function calls to method calls
    -- and create instantiations for the modules they are calls on

    -- XXX technically, we don't need to convert to method calls,
    -- XXX if we handle ANoInlineFun in aExprToCExpr ?

    let (defs2, noinline_instances) = getNoInlineInfo defs1

    -- ----------
    -- create the SimPackage

    let insts = apkg_state_instances apkg
        inst_map = mkAVInstMap insts
        -- Drop zero-width arguments from calls to non-primitive BSV modules
        -- (including noinline functions), matching SimPackage.getPortInfo and
        -- SimMakeCBlocks.cvtIFace.  Primitive modules (e.g. Probe#(Bit#(0)))
        -- keep their arguments so C++ templates match their method signatures.
        (defs, rules, iface) =
            dropNonPrimZeroWidthArgs inst_map defs2 (apkg_rules apkg) (apkg_interface apkg)

    -- ----------
    -- identify the gates used in the module (not just connected between mods)
    -- and assign unique numbers (to be the names for those gates in codegen)

    -- XXX Is it worth only keeping around the gates which are used as exprs
    -- XXX (or do we eventually want to dump VCDs for all gates, for example?)
    -- XXX Because maybe it's better to just walk the args and the submods
    -- XXX to get the full list, than to walk all AExprs of the module?
    -- XXX Note that some gates used directly in the ARule won't be included.
    let
        gates = findGates (apkg_inputs apkg) iface defs

    let simpkg = SimPackage {
                     sp_name = apkg_name apkg,
                     sp_is_wrapped = apkg_is_wrapped apkg,
                     sp_version = ver,
                     sp_pps = abmi_pps abi,
                     sp_size_params = apkg_size_params apkg,
                     sp_inputs = apkg_inputs apkg,
                     sp_clock_domains = apkg_clock_domains apkg,
                     sp_external_wires = apkg_external_wires apkg,
                     sp_reset_list = apkg_reset_list apkg,
                     sp_state_instances = inst_map,
                     sp_noinline_instances = noinline_instances,
                     sp_method_order_map = mkMethodOrderMap insts,
                     sp_local_defs = mkDefMap defs,
                     sp_rules = rules,
                     sp_interface = iface,
                     sp_schedule = abmi_aschedinfo abi,
                     sp_pathinfo = abmi_pathinfo abi,
                     sp_gate_map = gates,
                     sp_schedule_pragmas = apkg_schedule_pragmas apkg,
                     sp_spec_of = mspec
                 }

    return simpkg


-- ===============

simExpandSched :: [(String, (ABinModInfo,String))] -> HierMap -> InstModMap ->
                  String -> IO [SimSchedule]
simExpandSched abis0 hiermap instmap topmod = do

    let abis = [ (n,mi) | (n,(mi,_)) <- abis0 ]

    -- ----------
    -- merge the schedules

    combscheds_by_domain -- :: [(AClock, CombSchedInfo)]
        <- mergeSchedules abis hiermap instmap topmod

    -- ----------
    -- create the SimSchedule

    let
        mkPosSched (aclk, csi) =
            let (sched_graph, sched_order) = flattenCombSchedGraph csi

                (sched_nodes, exec_nodes) = partition isSchedNode sched_order
                urgency_order = map getSchedNodeId sched_nodes
                earliness_order = map getSchedNodeId exec_nodes
                find_conflicts i =
                    M.findWithDefault [] i (csi_conflicts csi)
                conflict_pairs =
                    map (\i -> (i,find_conflicts i)) urgency_order
                asched = ASchedule [ASchedEsposito conflict_pairs]
                                   (reverse earliness_order)
                di = headOrErr "simExpandSched"
                               (M.elems (csi_domain_info_map csi))
                early_rules = di_clock_crossing_rules di
                before_early_rules =
                    concat [ filter (\x -> (getSchedNodeId x) /= r) ns
                           | (n,ns) <- sched_graph
                           , let r = getSchedNodeId n
                           , r `elem` early_rules
                           ]
            in if (null before_early_rules)
               then SimSchedule { ss_clock = aclk
                                , ss_posedge = True
                                , ss_schedule = asched
                                , ss_disjoint_rules_db = csi_drdb csi
                                , ss_sched_graph = sched_graph
                                , ss_sched_order = sched_order
                                , ss_domain_info_map = csi_domain_info_map csi
                                , ss_early_rules = early_rules
                                }
               else internalError $ "unexpected nodes before clock-crossing rule: " ++
                                    (show before_early_rules)

        pos_scheds = map mkPosSched combscheds_by_domain

    let showSchedOrder ss =
            traceM ("sched order: " ++ ppReadable (ss_sched_order ss))
    when trace_mergesched $
        mapM_ showSchedOrder pos_scheds

    -- ----------
    -- return all the schedules

    let simscheds = pos_scheds

    return simscheds

-- ---------------

flattenCombSchedGraph :: CombSchedInfo ->
                         ([(SchedNode, [SchedNode])], [SchedNode])
flattenCombSchedGraph csi =
  let
      sched_map = csi_sched_map csi
      rrmap = csi_rule_rel_map csi

      sched_graph = M.toList sched_map

      -- Sort the SchedNodes initially so we respect the stable ordering
      -- from the Ord instance, but still have fast comparisons for tsort.
      sorted_nodes = sort $ M.keys sched_map
      nodesToInt :: M.Map FastSchedNode Int
      nodesToInt = M.fromList $ zip (map FSN sorted_nodes) [0..]
      getInt n = M.findWithDefault (internalError "flattenCombSchedGraph.getInt")
                                   (FSN n)
                                   nodesToInt
      intToNodes :: M.Map Int SchedNode
      intToNodes = M.fromList $ zip [0..] sorted_nodes
      getNode i  = M.findWithDefault (internalError "flattenCombSchedGraph.getNode")
                                     i
                                     intToNodes
      sched_graph_int = M.toList $ M.mapKeys getInt $ M.map (map getInt) sched_map

      -- whether the ordering of two nodes is only because of
      -- foreign func uses (and therefore the edge can be dropped)
      isFFuncEdge (Exec r1, Exec r2) =
          case (M.lookup (r1,r2) rrmap) of
            Just (RuleRelationInfo
                      Nothing Nothing Nothing Nothing Nothing
                      (Just CFFuncArbitraryChoice)) -> True
            _ -> False
      isFFuncEdge _ = False

      findFFuncEdges scc =
          let -- XXX we could go through the trouble of finding
              -- XXX just the edges on the cycles, and even of finding
              -- XXX some minimal set of edges to break the cycles,
              -- XXX but it didn't seem worth the effort.
              pairs = allPairs $ map getNode scc
          in  filter isFFuncEdge pairs
  in
      case (tsort sched_graph_int) of
        Right order -> (sched_graph, map getNode order)
        Left sccs ->
          let
              edges_to_remove = concatMap findFFuncEdges sccs
              new_sched_map =
                  let updateFn n priors = case (delete n priors) of
                                             [] -> Nothing
                                             rest -> Just rest
                      -- (n1, n2) means delete n1 from n2's priors
                      foldFn (n1, n2) = M.update (updateFn n1) n2
                  in  foldr foldFn sched_map edges_to_remove
              new_sched_graph = M.toList new_sched_map
              new_sched_graph_int = M.toList $ M.mapKeys getInt $ M.map (map getInt) $ new_sched_map
          in
              -- try once more, with the bias edges removed
              case (tsort new_sched_graph_int) of
                Right order -> (new_sched_graph, map getNode order)
                Left [] -> internalError "empty scc"
                Left (scc:_) ->
                    let one_cycle = extractOneCycle_map new_sched_map (map getNode scc)
                    in  internalError ("cycle in combsched: " ++
                                       ppReadable one_cycle)


-- ===============
-- Merging schedules

-- This the intermediate data which is carried around while combining
-- AScheduleInfos.  After merging is done, this info is processed to
-- create the final SimSchedule.
data CombSchedInfo = CombSchedInfo
    {
      -- this is used to reconstruct the ASchedule
      csi_conflicts :: ConflictMap,
      csi_drdb :: DisjointRulesDB,
      -- from this we can get the sched_graph and
      -- (by flattening) the sched_order
      csi_sched_map :: SchedMap,
      csi_rule_rel_map :: RuleRelationMap,
      -- clock domain info (rules, clocked submods, resets)
      csi_domain_info_map :: DomainInfoMap
    }
  deriving (Eq, Show)

-- Just the conflict info from the RuleRelationDB
-- (the disjoint info cannot be accumulated across method calls)
type RuleRelationMap = M.Map (AId, AId) RuleRelationInfo

-- The schedule graphs will be converted from list to map for better access
type SchedMap = M.Map SchedNode [SchedNode]

-- The Esposito scheduler is a list of rules/methods paired with the
-- more urgent rules/methods that block it.  This pairing we will store
-- as a map, for better update and access.
type ConflictMap = M.Map AId [AId]

-- ------

-- A map from module name to the result of merging all the schedules
-- from submodules into this parent module.  This is the map we will
-- be building up from the leaves of the design, from an empty map.
type CSIMap = M.Map String CombSchedInfo


-- ----------

reverseSchedMap :: SchedMap -> SchedMap
reverseSchedMap smap = M.mapKeys unFSN $ M.map (map unFSN) $ reverseMap smap'
  where smap' = M.mapKeys FSN $ M.map (map FSN) smap

reverseConflictMap :: ConflictMap -> ConflictMap
reverseConflictMap cmap = reverseMap cmap

-- ----------

makeDomainMaps :: [AClockDomain] -> [ARule] -> [AVInst] -> [AIFace] ->
                  (DomainIdMap, DomainInfoMap)
makeDomainMaps cds rs insts iface =
    let
        -- convert a domain to its DomainId
        domainToDomainId cd = (emptyId, cd)

        -- empty info, for building up from
        emptyDomainInfo = DomainInfo {
                              di_clocks = [],
                              di_domains = [],
                              di_rules = [],
                              di_clock_crossing_rules = [],
                              di_prims = [],
                              di_prim_resets = [],
                              di_output_clocks = [],
                              di_clock_substs = []
                          }

      -- ----------
      -- domain Id map

        -- make a map from clocks visible in this module to their DomainId
        domain_id_map =
            makeDomainIdMap
                [ (aclk, domainToDomainId cd)
                      | (cd, aclks) <- cds,
                        aclk <- aclks ]

      -- ----------
      -- start the domain info map with just the domain info

        dinfoFromClks dom_id aclks = emptyDomainInfo { di_clocks = aclks,
                                                       di_domains = [dom_id] }

        dmap_with_clks =
            M.fromList [ (dom_id, dinfoFromClks dom_id aclks)
                       | (cd, aclks) <- cds
                       , let dom_id = domainToDomainId cd
                       ]

      -- ----------
      -- accumulate rule info

        singleRule r False = emptyDomainInfo { di_rules = [r] }
        singleRule r True  = emptyDomainInfo { di_rules = [r]
                                             , di_clock_crossing_rules = [r] }

        -- assumes no duplicates

        accumRule :: ARule -> DomainInfoMap -> DomainInfoMap
        accumRule r map_so_far =
            let rid = arule_id r
                cd = getWPropDomain rid (arule_wprops r)
                clock_crossing = RPclockCrossingRule `elem` (arule_pragmas r)
                new_dom = domainToDomainId cd
                new_rl = singleRule rid clock_crossing
            in
                M.insertWith joinDomainInfo new_dom new_rl map_so_far

        -- add the rules to the map
        dmap_with_clks_rules = foldr accumRule dmap_with_clks rs

      -- ----------
      -- accumulate primitive info

        singlePrim p@(pid, (arg_id, _)) True =
            emptyDomainInfo { di_prims = [p]
                            , di_prim_resets = [(pid, arg_id)]
                            }
        singlePrim p False =
            emptyDomainInfo { di_prims = [p] }

        -- primtives
        prim_names = map sb_name primBlocks

        accumPrim :: AVInst -> DomainInfoMap -> DomainInfoMap
        accumPrim p map_so_far
          | (getVNameString (vName (avi_vmi p)) `notElem` prim_names) = map_so_far
        accumPrim p map_so_far =
            let pid = avi_vname p
                -- all the clock arguments to the module
                clk_infos = [ (aclk, arg_id)
                                | (ClockArg arg_id, clk_expr) <- getInstArgs p,
                                  let aclk = getClkFromAExpr clk_expr,
                                  -- don't count the ones with no clock
                                  not (isNoClock aclk)
                                  ]
                -- (input) clocks associated with input resets
                rst_clks =
                    nub $ [ c | (r, (mp, (Just c)))
                                    <- input_resets (vRst (avi_vmi p)),
                                -- ignore resets which don't have a port
                                isJust mp ]
                -- convert it to the DomainInfo form
                infoToEntry :: (AClock, AId) -> (DomainId, DomainInfo)
                infoToEntry (aclk, arg_id) =
                  let has_reset = arg_id `elem` rst_clks
                  in (findDomainId domain_id_map aclk,
                      singlePrim (pid, (arg_id, aclk)) has_reset)
                new_entries = map infoToEntry clk_infos
                new_map = M.fromListWith joinDomainInfo new_entries
            in
                M.unionWith joinDomainInfo new_map map_so_far

        dmap_with_clks_rules_prims =
            foldr accumPrim dmap_with_clks_rules insts

      -- ----------
      -- add the output clocks

        singleOutClk c = emptyDomainInfo { di_output_clocks = [c] }

        outclks = [ (findDomainId domain_id_map aclk,
                     singleOutClk (clk_id, aclk))
                        | (AIClock clk_id aclk _) <- iface,
                          -- noClock has no domain
                          not (isNoClock aclk) ]

        dmap_with_clks_rules_prims_outclks =
            let outclk_map = M.fromListWith joinDomainInfo outclks
            in M.unionWith joinDomainInfo outclk_map dmap_with_clks_rules_prims

      -- ----------
      -- return the result

    in
        (domain_id_map, dmap_with_clks_rules_prims_outclks)


-- This assumes no duplicates (uses ++ instead of `union`)
joinDomainInfo :: DomainInfo -> DomainInfo -> DomainInfo
joinDomainInfo di1 di2 =
    DomainInfo {
        di_clocks = (di_clocks di1) ++ (di_clocks di2),
        di_domains = (di_domains di1) ++ (di_domains di2),
        di_rules = (di_rules di1) ++ (di_rules di2),
        di_clock_crossing_rules = (di_clock_crossing_rules di1) ++ (di_clock_crossing_rules di2),
        di_prims = (di_prims di1) ++ (di_prims di2),
        di_prim_resets = (di_prim_resets di1) ++ (di_prim_resets di2),
        di_output_clocks = (di_output_clocks di1) ++ (di_output_clocks di2),
        di_clock_substs = (di_clock_substs di1) ++ (di_clock_substs di2)
    }

-- ----------

substInputClockInDomainInfo :: AClock -> AClock -> DomainInfo -> DomainInfo
substInputClockInDomainInfo child_clk parent_clk child_dom_info =
    let
        clocks      = di_clocks               child_dom_info
        domains     = di_domains              child_dom_info
        rules       = di_rules                child_dom_info
        cross_rules = di_clock_crossing_rules child_dom_info
        prims       = di_prims                child_dom_info
        prim_resets = di_prim_resets          child_dom_info
        output_clks = di_output_clocks        child_dom_info
        clk_substs  = di_clock_substs         child_dom_info

        -- ----------
        -- clocks are unchanged

        clocks'  = clocks
        domains' = domains

        -- ----------
        -- the set of rules remains the same

        rules'       = rules
        cross_rules' = cross_rules

        -- ----------
        -- Replace the child clock with the parent clock in primitives
        -- (this will include any gate from the parent)

        substPrim (inst, (arg_id, clk)) | clk == child_clk
            = (inst, (arg_id, parent_clk))
        substPrim p = p

        prims' = map substPrim prims

        -- reset ids are unchanged
        prim_resets' = prim_resets

        -- ----------
        -- Output clocks which come from input clocks should be substituted

        substOutputClk (clk_id, aclk) | aclk == child_clk
                         = (clk_id, parent_clk)
        substOutputClk c = c

        output_clks' = map substOutputClk output_clks

        -- ----------
        -- Substitute in the clock substitutions and add this substitution

        substClockSubst (orig_clk, new_clk) | new_clk == child_clk
                          = (orig_clk, parent_clk)
        substClockSubst s = s

        clk_substs' = [(child_clk, parent_clk)] ++
                      (map substClockSubst clk_substs)

        -- ----------
    in
        DomainInfo {
            di_clocks               = clocks',
            di_domains              = domains',
            di_rules                = rules',
            di_clock_crossing_rules = cross_rules',
            di_prims                = prims',
            di_prim_resets          = prim_resets',
            di_output_clocks        = output_clks',
            di_clock_substs         = clk_substs'
        }

-- ----------

substOutputClockInDomainInfo :: AClock -> AClock -> DomainInfo -> DomainInfo
substOutputClockInDomainInfo parent_clk child_clk parent_dom_info =
    let
        clocks      = di_clocks               parent_dom_info
        domains     = di_domains              parent_dom_info
        rules       = di_rules                parent_dom_info
        cross_rules = di_clock_crossing_rules parent_dom_info
        prims       = di_prims                parent_dom_info
        prim_resets = di_prim_resets          parent_dom_info
        output_clks = di_output_clocks        parent_dom_info
        clk_substs  = di_clock_substs         parent_dom_info

        -- ----------
        -- clocks are unchanged
        -- (the child clock will be added when we join the domain infos)

        clocks'  = clocks
        domains' = domains

        -- ----------
        -- the set of rules remains the same

        rules'       = rules
        cross_rules' = cross_rules

        -- ----------
        -- Replace the parent clock with the child clock in primitives

        substPrim (inst, (arg_id, clk)) | clk == parent_clk
            = (inst, (arg_id, child_clk))
        substPrim p = p

        prims' = map substPrim prims

        -- reset ids are unchanged
        prim_resets' = prim_resets

        -- ----------
        -- Output clocks

        substOutputClk (clk_id, aclk) | aclk == parent_clk
                         = (clk_id, child_clk)
        substOutputClk c = c

        output_clks' = map substOutputClk output_clks

        -- ----------
        -- Substitute in the clock substitutions and add this substitution

        substClockSubst (orig_clk, new_clk) | new_clk == parent_clk
                          = (orig_clk, child_clk)
        substClockSubst s = s

        clk_substs' = [(parent_clk, child_clk)] ++
                      (map substClockSubst clk_substs)

        -- ----------
    in
        DomainInfo {
            di_clocks               = clocks',
            di_domains              = domains',
            di_rules                = rules',
            di_clock_crossing_rules = cross_rules',
            di_prims                = prims',
            di_prim_resets          = prim_resets',
            di_output_clocks        = output_clks',
            di_clock_substs         = clk_substs'
        }

-- ----------

mergeSchedules :: [(String, ABinModInfo)] -> HierMap -> InstModMap ->
                  String -> IO [(AClock, CombSchedInfo)]
mergeSchedules abis hiermap instmap topmod = do
    -- ----------
    -- trace

    let showSched abi =
            traceM ("sched (" ++
                    ppReadable (apkg_name (abmi_apkg abi)) ++ "): " ++
                    ppReadable (asi_sched_graph (abmi_aschedinfo abi)))
    when trace_mergesched $
        mapM_ showSched (map snd abis)

    -- ----------

    let pu_map = mkParentUseModMap abis
        smap = combineSchedInfos abis hiermap instmap pu_map topmod M.empty
        combschedinfo = case (M.lookup topmod smap) of
                            Just x -> x
                            Nothing -> internalError "combschedinfo"

    -- ----------
    -- trace of the result

    when trace_mergesched $ do
        traceM ("comb sched_map = " ++
                ppReadable (csi_sched_map combschedinfo))
        traceM ("comb conflicts = " ++
                ppReadable (csi_conflicts combschedinfo))

    -- ----------
    -- return the result

    -- XXX combineSchedInfos could have been splitting the CSIs by domain
    -- XXX as it was building up from the leaves.  Here, we have built one
    -- XXX graph and kept rule domain info alongside, so that we can split
    -- XXX the graph at the end.

    -- since the domain info hasn't been built with methods, we'll need to
    -- pass them in, to add them.  (we didn't build with them, because for
    -- each submodule, we throw the method info away, so it's wasted work)
    let res = let topabi = getABI topmod abis
                  topifc = apkg_interface (abmi_apkg topabi)
              in  splitCSIByClock topifc combschedinfo

    when trace_bs_mcd $ do
        let getSchedIds es =
                nub $ concat $
                [ [getSchedNodeId n1] ++ map getSchedNodeId n2s
                    | (n1, n2s) <- es ]
            domain_tuples =
                [ (cd, rs) | (cd, csi) <- res,
                              let rs = getSchedIds
                                           (M.toList (csi_sched_map csi)) ]
        traceM ("merged domains = " ++ ppReadable domain_tuples)

    return res

-- ----

splitCSIByClock :: [AIFace] -> CombSchedInfo -> [(AClock, CombSchedInfo)]
splitCSIByClock topifc csi =
    let
        confls = csi_conflicts csi -- ConflictMap
        drdb = csi_drdb csi -- DisjointRulesDB
        smap = csi_sched_map csi -- SchedMap
        dmap = csi_domain_info_map csi -- DomainInfoMap
        rrmap = csi_rule_rel_map csi -- RuleRelationMap

        -- make a map from domain to the top-level methods in that domain
        ifc_dmap =
            let accumMeth (AIClock {}) map_so_far = map_so_far
                accumMeth (AIReset {}) map_so_far = map_so_far
                accumMeth m map_so_far =
                    let mid = aif_name m
                        cd = getWPropDomain mid (aif_props m)
                    in  M.insertWith (++) cd [mid] map_so_far
            in  foldr accumMeth M.empty topifc

        getDomainMeths cd = case (M.lookup (snd cd) ifc_dmap) of
                                Nothing -> []
                                Just ms -> ms

        -- from all the clocks in a domain, choose the best
        countChars :: Char -> String -> Int
        countChars _ []     = 0
        countChars t (c:cs) = (if (c == t) then 1 else 0) + (countChars t cs)
        numLevels :: Char -> AExpr -> Int
        numLevels d e@(ASPort _ i)     = 1 + ((countChars d) . getIdString) i
        numLevels d e@(AMGate _ i1 i2) = 1 + ((countChars d) . getIdString) i1 + ((countChars d) . getIdString) i2
        numLevels _ _                  = 0
        cmp_clk :: AClock -> AClock -> Ordering
        cmp_clk (AClock o1 g1) (AClock o2 g2)
          | (numLevels '.' g1) < (numLevels '.' g2) = LT
          | (numLevels '.' g1) > (numLevels '.' g2) = GT
          | (numLevels '.' o1) < (numLevels '.' o2) = LT
          | (numLevels '.' o1) > (numLevels '.' o2) = GT
          | otherwise = (numLevels '$' o1) `compare` (numLevels '$' o2)
        findBestClock :: [AClock] -> AClock
        findBestClock aclks =
           let sorted_clks = sortBy cmp_clk aclks
           in  headOrErr "splitCSIByClock: no clocks found" sorted_clks

        domains :: [(DomainId, DomainInfo)]
        --domains = filter clocks_something $ M.toList dmap
        domains = M.toList dmap

        -- for each domain, extract the CSI for that domain
        extractCSI (cd, dinfo) =
            let aclk = findBestClock (di_clocks dinfo)
                cd_rules = di_rules dinfo
                cd_methods = getDomainMeths cd
                cd_rules_and_meths = cd_rules ++ cd_methods
                csi = CombSchedInfo {
                         csi_conflicts = extractConflicts cd_rules_and_meths,
                         csi_drdb = extractDRDB cd_rules_and_meths,
                         csi_sched_map = extractSchedMap cd_rules_and_meths,
                         csi_domain_info_map = M.singleton cd dinfo,
                         csi_rule_rel_map = extractRuleRelMap cd_rules_and_meths
                      }
            in (aclk, csi)

        -- XXX leave them as the full info for now
        extractConflicts _ = confls
        extractDRDB _ = drdb
        extractRuleRelMap _ = rrmap

        extractSchedMap :: [ARuleId] -> SchedMap
        extractSchedMap cd_rs =
            let cd_rs_set = S.fromList cd_rs
                -- func to see if a SchedNode is in the domain
                inDomain :: SchedNode -> Bool
                inDomain sn = (getSchedNodeId sn) `S.member` cd_rs_set

                -- flatten to a list
                es = M.toList smap
                -- remove the nodes which aren't in the list
                es' = filter (inDomain . fst) es
                -- if there are any outgoing edges not in the cd_rs, error
                checkKeys (r,vs) =
                    let err_rs = filter (not . inDomain) vs
                    in  if (null err_rs)
                        then (r,vs)
                        else internalError ("schedMap not disjoint: " ++
                                            ppReadable (r, err_rs))
            in
                M.fromList (map checkKeys es')
    in
        map extractCSI domains


-- ----------

{-
-- Example sched_graph from mkGCD
-- Note that the Sched nodes will eventually become RDY value methods,
-- but at this point those separate "methods" don't exist.
sched (mkGCD): [(Sched start, []),
 (Exec start, [Sched start, Exec result]),
 (Sched result, []),
 (Exec result, [Sched result]),
 (Sched RL_sub, [Sched start]),
 (Exec RL_sub, [Sched RL_sub]),
 (Sched RL_flip, [Sched start]),
 (Exec RL_flip, [Sched RL_flip])]
-}

-- Recursive function which merges the AScheduleInfos from
-- all the ABinModInfos in the design, according to the hierarchy,
-- to produce a CSIMap for all the module types in the design
-- (from which we'll just take the CSI associated with the top
-- module type, but the others are in the map for merging along
-- the way).
combineSchedInfos :: [(String, ABinModInfo)] ->
                     HierMap -> InstModMap -> ParentUseModMap ->
                     String -> CSIMap -> CSIMap
combineSchedInfos abis hiermap instmap pu_map curmod smap =
    let
        -- the map for this module
        use_map = findParentUseMap pu_map curmod

        curmod_abi = getABI curmod abis

        -- this returns the Id map separately
        -- (no need for it to be stored an accumulated in the CSI;
        --  it's like the parent use map)
        (dom_id_map, curmod_csi) = makeCSIForModule curmod_abi

        -- map from inst name as String to its AVInst
        avi_map =
            let curmod_avis = apkg_state_instances (abmi_apkg curmod_abi)
            in  M.fromList $
                    map (\i -> (getIdString (avi_vname i), i)) curmod_avis
        -- function to lookup an AVInst
        getAVInst s =
            case (M.lookup s avi_map) of
                Just avi -> avi
                Nothing -> internalError ("SimExpand.getAVInst: " ++
                                          "cannot find " ++ s)

        -- don't follow prim modules
        prim_names = map sb_name primBlocks
    in
        case (M.lookup curmod smap) of
          Just cschedinfo -> smap
          Nothing ->
            case (M.lookup curmod hiermap) of
              Nothing -> internalError ("combineSchedInfos: " ++ curmod)
              -- the noinline instances don't have schedule info,
              -- so it's okay to ignore them
              Just ([],_) -> M.insert curmod curmod_csi smap
              Just (insts, _) ->
                let
                    foldfunc :: (String, String) ->
                                (ABinModInfo, CombSchedInfo, CSIMap) ->
                                (ABinModInfo, CombSchedInfo, CSIMap)
                    foldfunc (inst, mod) (p_abi, p_csi, smap) =
                      let s_abi = getABI mod abis
                          smap' = combineSchedInfos
                                      abis hiermap instmap pu_map mod smap
                          s_csi = case (M.lookup mod smap') of
                                      Just x -> x
                                      Nothing ->
                                          internalError ("s_csi: " ++ mod)
                      in
                        if (mod `elem` prim_names)
                        then
                          let csi' = combinePrimClocks dom_id_map p_csi
                                                       inst (getAVInst inst)
                                                       mod
                          in (p_abi, csi', smap)
                        else
                          let csi' = combineCombSchedInfo use_map dom_id_map
                                                          p_abi p_csi
                                                          inst (getAVInst inst)
                                                          s_abi s_csi
                          in (p_abi, csi', smap')
                    (_, combined_csi, new_smap) =
                        foldr foldfunc (curmod_abi, curmod_csi, smap) insts
                in
                    M.insert curmod combined_csi new_smap


-- Given a module ABI, construct the initial CSI for the module,
-- from its schedule and package.
makeCSIForModule :: ABinModInfo -> (DomainIdMap, CombSchedInfo)
makeCSIForModule curmod_abi =
    let
        curmod_aschedinfo = abmi_aschedinfo curmod_abi

        curmod_graph = asi_sched_graph curmod_aschedinfo
        curmod_sched_map = M.fromList curmod_graph

        curmod_conflicts =
            case (asi_schedule curmod_aschedinfo) of
                (ASchedule [ASchedEsposito cs] _) -> M.fromList cs
                x -> internalError ("curmod_conflicts: " ++ ppReadable x)

        curmod_drdb = exclRulesDBToDisjRulesDB $
                          asi_exclusive_rules_db curmod_aschedinfo

        (RuleRelationDB _ curmod_rule_rel_map)
            = asi_rule_relation_db curmod_aschedinfo

        curmod_apkg    = abmi_apkg            curmod_abi
        curmod_domains = apkg_clock_domains   curmod_apkg
        curmod_rules   = apkg_rules           curmod_apkg
        curmod_insts   = apkg_state_instances curmod_apkg
        curmod_iface   = apkg_interface       curmod_apkg
        (curmod_dom_id_map, curmod_dmap) =
            makeDomainMaps curmod_domains curmod_rules
                curmod_insts curmod_iface

        csi = CombSchedInfo {
                  csi_conflicts = curmod_conflicts,
                  csi_drdb = curmod_drdb,
                  csi_sched_map = curmod_sched_map,
                  csi_rule_rel_map = curmod_rule_rel_map,
                  csi_domain_info_map = curmod_dmap
              }
    in
        -- return the domain Id map separately
        --     we *could* store the Id map in the CSI,
        --     but right now we don't ever need the info from the children
        --     (it's like the parent use info)
        --     so it's not really something we accumulate and need at the end.
        --     conceivable, though, we *could* accumulate it, by qualifying
        --     the clocks ... in case someday we want the info?
        (curmod_dom_id_map, csi)


-- ----------

-- Function to merge one submodule's CombSchedInfo into its parent's info.
-- This will be folded across all the submodule instances in a parent mod.
combineCombSchedInfo :: ParentUseMap -> DomainIdMap ->
                        ABinModInfo -> CombSchedInfo ->
                        String -> AVInst ->
                        ABinModInfo -> CombSchedInfo ->
                        CombSchedInfo
combineCombSchedInfo use_map domain_id_map parent_abi parent_csi
                     inst avinst child_abi child_csi =
    -- for each node of parent that references a method of the submod,
    -- add an edge from the parent node to all places pointed to from
    -- the Sched node for calls to RDY methods and Exec node for calls
    -- the actual non-RDY methods.
    let
        parent_nodes = M.keys (csi_sched_map parent_csi)

        -- mapping from Rdy Id back to its method Id
        -- XXX store this in the info for a module?
        rdy_map = mkRdyMap child_abi

        -- for each node in the parent schedule, find its uses in the child
        makeParentNodeUses node = (node, findUses use_map rdy_map inst node)

        parent_uses = map makeParentNodeUses parent_nodes

        -- once we join the child methods to the parent rules which use
        -- them, we need to remove all the methods from the child's
        -- schedule graph and conflicts (even the methods not used by
        -- any parent rules), so we need to know which are the method Ids
        child_apkg = abmi_apkg child_abi
        child_meth_set = S.fromList $ map aif_name (apkg_interface child_apkg)

        -- combine each part of the CSI
        comb_sched_map = combineSchedMap inst parent_uses
                             child_meth_set
                             (csi_sched_map parent_csi)
                             (csi_sched_map child_csi)
        comb_conflicts = combineSchedConflicts inst parent_uses
                             child_meth_set
                             (csi_conflicts parent_csi)
                             (csi_conflicts child_csi)
        comb_drdb = combineSchedDRDB inst parent_uses
                        child_meth_set
                        (csi_drdb parent_csi)
                        (csi_drdb child_csi)
        comb_rule_rel_db = combineSchedRuleRelDB inst parent_uses
                               child_meth_set
                               (csi_rule_rel_map parent_csi)
                               (csi_rule_rel_map child_csi)
        comb_domain_info_map =
            combineDomainInfoMap inst avinst
                                 domain_id_map
                                 (csi_domain_info_map parent_csi)
                                 (csi_domain_info_map child_csi)
    in
        CombSchedInfo {
            csi_conflicts = comb_conflicts,
            csi_drdb = comb_drdb,
            csi_sched_map = comb_sched_map,
            csi_rule_rel_map = comb_rule_rel_db,
            csi_domain_info_map = comb_domain_info_map
        }


-- Function to merge one submodule's CombSchedInfo into its parent's info.
-- This will be folded across all the submodule instances in a parent mod.
combinePrimClocks :: DomainIdMap -> CombSchedInfo -> String -> AVInst ->
                     String -> CombSchedInfo
combinePrimClocks domain_id_map parent_csi inst avinst mod =
    let
        -- combine the domain info for the primitive
        comb_domain_info_map =
          case (getPrimDomainInfo avinst mod) of
            (Just (new_avinst, prim_domains, prim_output_clks)) ->
              combineDomainInfoMap inst new_avinst
                                   domain_id_map
                                   (csi_domain_info_map parent_csi)
                                   (snd (makeDomainMaps prim_domains
                                                        [] -- no rules
                                                        [] -- no subinstances
                                                        prim_output_clks))

            Nothing ->  -- nothing to add, so pass parent through
              csi_domain_info_map parent_csi
    in parent_csi { csi_domain_info_map = comb_domain_info_map }

-- ----------

-- Functions to merge the individual fields of the CombSchedInfo for
-- a submodule into its parent module's CombSchedInfo.


combineDomainInfoMap :: String -> AVInst ->
                        DomainIdMap -> DomainInfoMap -> DomainInfoMap ->
                        DomainInfoMap
combineDomainInfoMap inst avinst
                     parent_id_map parent_info_map child_info_map =
    let
        -- - remove the nodes for methods
        --   (calling rules in parent module will have the appropriate domain)
        -- - qualify rule names in the child module
        -- - substitute the child's domain names for their names from the
        --   parent module (for clocks coming from the parent)
        -- - XXX substitute parent's domain names for names from the child
        --   XXX module (for clocks coming from the child)

        child_edges = M.toList child_info_map
        -- there are no methods in the domain info (we only added rules)
        child_rule_edges = child_edges

        -- qualify the domain info
        qual_child_edges =
            let qualifyEdge (d, di) = (qualifyChildDomainId inst d,
                                       qualifyChildDomainInfo inst di)
            in  map qualifyEdge child_rule_edges

        -- Make a map from the input clocks of the child module
        -- to the domain it is connected to in the parent module
        -- (and the gate of the particular clock in that domain).
        -- The value is Nothing if the input is noClock, and the
        -- child domain should therefore be removed.
        input_clock_substs :: [(AClock, Maybe (DomainId, AClock))]
        input_clock_substs =
            let vmi = avi_vmi avinst
                mkInputAClock osc mgate =
                    let osc_expr = ASPort aTBool (vName_to_id osc)
                        gate_expr =
                            case (mgate) of
                                Nothing -> aTrue
                                Just gate -> ASPort aTBool (vName_to_id gate)
                    in  AClock osc_expr gate_expr
                -- substitute the input argument with substs so far
                substArgClk dom_id aclk =
                    let dinfo = findDomainInfo parent_info_map dom_id
                    in  applyClockSubst (di_clock_substs dinfo) aclk
            in
            [ (qual_child_aclk, maybe_domain)
                | (ClockArg child_clk_id, clk_expr) <- getInstArgs avinst,
                  -- this filters out clocks which aren't connected
                  (osc, mgate) <- maybeToList $
                                      lookupInputClockWires child_clk_id vmi,
                  let qual_child_aclk = qualifyChildAClock inst $
                                            mkInputAClock osc mgate,
                  let aclk = getClkFromAExpr clk_expr,
                  let maybe_domain =
                          if (isNoClock aclk)
                          then Nothing
                          else let dom_id = findDomainId parent_id_map aclk
                                   aclk' = substArgClk dom_id aclk
                               in  Just (dom_id, aclk')
            ]

        -- pairs domains in the parent module with child output clocks
        output_clock_substs :: [(DomainId, (AId, AClock))]
        output_clock_substs =
            let
                child_id = avi_vname avinst
                out_clocks = getOutputClockWires avinst
                mkAClock clk_id osc_wire Nothing =
                    AClock (ASPort (ATBitC 1) osc_wire)
                           (aSBool True)
                mkAClock clk_id osc_wire (Just gate_wire) =
                    AClock (ASPort (ATBitC 1) osc_wire)
                           (AMGate (ATBitC 1) child_id clk_id)
                pairWithParentDomain (clk_id, clk_info, maybe_gate_info) =
                    let aclk = mkAClock clk_id clk_info maybe_gate_info
                    in  case (findMaybeDomainId parent_id_map aclk) of
                            Nothing -> Nothing
                            Just dom_id -> Just (dom_id, (clk_id, aclk))
            in
                mapMaybe pairWithParentDomain out_clocks

        -- pair a child output clock name with the parent domain and
        -- the aclk as seen by the parent
        --   if an output clock couldn't be found in the parent domain,
        --   then it will not be in this list (but that's OK, because it
        --   either means that the output is unused or that it is defined
        --   from an input clock which is noClock)
        parent_outclk_map :: [(AId, (DomainId, AClock))]
        parent_outclk_map =
            [ (clk_id, (dom_id, aclk))
                | (dom_id, (clk_id, aclk)) <- output_clock_substs ]

        -- ----------

        -- Now we do two things:
        -- For each child domain,
        --   * if the domain has an input clock, then change the domain Id
        --     to the parent Id, and subst the parent clock/gate in the info
        --   * else if the domain has an output clock, then change the
        --     domain Id to the parent Id (if it's both an input and output,
        --     then the first case will handle it)
        --   * otherwise, do nothing
        -- For each parent domain,
        --   * if the domain includes an output clock, then substitute any
        --     references to the clock/gate in the info with the clock used
        --     in the child to define the output clock
        --     (do this for each output clock in the domain)
        --     (if the expression is noClock ... subst appropriately?)
        --     * output clocks which are input clocks need to be properly
        --       handled in the parent domain:  the substitution in the
        --       parent should use the value connected to the input and
        --       if the input is noClock, then ... such uses should be
        --       removed?  or the domain won't exist anyway in the parent?
        --   * otherwise, do nothing

        -- Then the new child edges are added to the updated parent map
        -- (any child edges which have been renamed to have parent domain
        -- names will have their info merged with the existing parent info).

        -- ----------

        -- find if a child AClock is an input clock
        -- and return the parent domain (Nothing if the argument was noClock)
        findInputClockInfo :: AClock ->
                              Maybe (AClock, Maybe (DomainId, AClock))
        findInputClockInfo aclk =
            lookup aclk input_clock_substs >>=
            \v -> Just (aclk, v)

        -- find if a child AClock is an output clock
        -- and return the parent domain
        findOutputClockInfo :: AId -> Maybe (DomainId, AClock)
        findOutputClockInfo clk_id = lookup clk_id parent_outclk_map

        -- function to see if any clocks in the given child domain are
        -- input clocks and, if so, what parent domain they belong to
        findInputParentDomain :: DomainInfo ->
                                 [(AClock, Maybe (DomainId, AClock))]
        findInputParentDomain child_dom_info =
            let child_clks = di_clocks child_dom_info
            in mapMaybe findInputClockInfo child_clks

        -- function to see if any clocks in the given child domain are
        -- output clocks and, if so, what parent domain they belong to
        findOutputParentDomain :: DomainInfo -> Maybe DomainId
        findOutputParentDomain child_dom_info =
            let child_outclks = map fst $ di_output_clocks child_dom_info
                parent_domains :: [DomainId]
                parent_domains =
                    nub $ map fst $ mapMaybe findOutputClockInfo child_outclks
            in  case (parent_domains) of
                  -- no output clock in this domain
                  [] -> Nothing
                  -- one output domain
                  [d] -> Just d
                  -- multiple output domains should not be possible?
                  ds -> internalError
                            ("combineDomainInfoMap: " ++
                             "output clocks in same domain in the child " ++
                             "but different domains in the parent")

        -- substitute for clocks coming from the parent
        -- (domains which are connected to noClock are removed)
        subst_qual_child_edges =
            let
                -- for child domains which contains clocks coming from the
                -- parent, replace the child domain id with the parent's
                -- domain id (so that this DomainInfo is added to the
                -- existing entry for that domain)
                substDomain :: (DomainId, DomainInfo) ->
                               Maybe (DomainId, DomainInfo)
                substDomain edge@(child_dom_id, child_dom_info) =
                    case (findInputParentDomain child_dom_info) of
                        [] ->
                            case (findOutputParentDomain child_dom_info) of
                                Nothing ->
                                    -- no change
                                    Just edge
                                Just parent_dom_id ->
                                    -- same info, but add to the parent domain
                                    Just (parent_dom_id, child_dom_info)
                        ds | any (\(_,md) -> isNothing md) ds ->
                            -- remove this clock
                            Nothing
                        ds ->
                            -- substitute each (child,parent) clock pair
                            -- to create the new domain info
                            let parent_dom_id =
                                  case ds of
                                     ((_, Just (i,_)):_) -> i
                                     _ -> internalError "combineDomainInfoMap substDomain"
                                ps = [ (c,p) | (c, Just(_,p)) <- ds ]
                                sub dom_info (child_clk,parent_clk) =
                                    substInputClockInDomainInfo child_clk
                                                                parent_clk
                                                                dom_info
                                new_dom_info = foldl sub child_dom_info ps
                            in Just (parent_dom_id, new_dom_info)
            in
                catMaybes $ map substDomain qual_child_edges

        -- pair a child output clock name with the aclk as seen by the child
        -- (uses the substituted child edges, to account for input clocks
        -- which are used by output clocks; if the input clock was noClock,
        -- then the clk_id won't be found in this map, so assume noClock
        -- if not found)
        child_outclk_map :: [(AId, AClock)]
        child_outclk_map =
            concatMap (di_output_clocks . snd) subst_qual_child_edges

        -- update the parent map, with any output clocks
        subst_parent_info_map =
            let
                -- returns Nothing if the info is not to be changed
                -- and otherwise returns Just the updated info
                substDomain :: (DomainId, DomainInfo) ->
                               Maybe (DomainId, DomainInfo)
                substDomain edge@(parent_dom_id, parent_dom_info) =
                    case (lookup parent_dom_id output_clock_substs) of
                        Nothing -> Nothing
                        Just (clk_id, aclk_in_parent) ->
                          case (lookup clk_id child_outclk_map) of
                            Just aclk_in_child ->
                              Just $
                               (parent_dom_id,
                                substOutputClockInDomainInfo
                                  aclk_in_parent aclk_in_child parent_dom_info)
                            Nothing ->
                              -- the domain is empty, so substitute noClock
                              Just $
                               (parent_dom_id,
                                substOutputClockInDomainInfo
                                  aclk_in_parent noClock parent_dom_info)

                -- get the changed edges
                changed_edges =
                    catMaybes $ map substDomain (M.toList parent_info_map)
            in
                -- update the parent map
                -- (taking advantage of the fact that "add" overwrites)
                (M.fromList changed_edges) `M.union` parent_info_map

        -- ----------

        -- remove output clocks from the child edges before joining
        -- to the parent, since they are not outputs of the parent
        subst_qual_child_edges_no_outclks =
            let rmOutClks dinfo = dinfo { di_output_clocks = [] }
            in  mapSnd rmOutClks subst_qual_child_edges

        subst_child_info_map = M.fromListWith joinDomainInfo subst_qual_child_edges_no_outclks
        combinedInfo = M.unionWith joinDomainInfo subst_child_info_map subst_parent_info_map
    in  combinedInfo


combineSchedDRDB :: String -> [(SchedNode,[SchedNode])] -> S.Set AId ->
                    DisjointRulesDB -> DisjointRulesDB ->
                    DisjointRulesDB
combineSchedDRDB inst parent_use_map child_meth_set parent_map child_map =
    let
        -- start by adding all nodes in the child map to the parent map,
        -- which requires qualifying all the nodes of the child
        -- (but don't include methods)
        isMethId i = i `S.member` child_meth_set
        child_edges = mapSnd S.toList (M.toList child_map)
        child_rule_edges =
            let -- first remove edges from method Ids
                edges' = filter (not . isMethId . fst) child_edges
            in  -- then remove edges to method Ids
                map (\ (n,ns) -> (n, filter (not . isMethId) ns)) edges'
        -- qualify the remaining edges
        qual_child_edges = mapSnd (S.fromList) $
                               qualifyChildDRDBGraph inst child_rule_edges
        start_comb_map = (M.fromList qual_child_edges) `M.union` parent_map

        -- the disjoint map should be the same in both directions,
        -- so no need to reverse it!

        -- but combine sched and exec nodes of parent rules and
        -- remove uses of sched node (RDY signals) and flatten to just AId
        flat_use_map =
            let convEdge (snode, ns) =
                    (getSchedNodeId snode,
                     map getSchedNodeId (filter (not . isSchedNode) ns))
                flat_edges = map convEdge parent_use_map
            in  foldr (uncurry (M.insertWith union)) M.empty flat_edges

        -- but we do need to reverse the use map
        rev_flat_use_map = reverseMap flat_use_map

        findDisjointChildRules :: AId -> [AId]
        findDisjointChildRules methId =
            case (M.lookup methId child_map) of
                Nothing -> []
                Just nset -> filter (not . isMethId) (S.toList nset)

        findDisjointParentRules :: AId -> [AId]
        findDisjointParentRules methId =
            case (M.lookup methId child_map) of
                Nothing -> []
                Just nset ->
                    let meths = filter isMethId (S.toList nset)
                        lookupMeth m =
                            case (M.lookup m rev_flat_use_map) of
                                Nothing -> []
                                Just parent_ns -> parent_ns
                    in  foldr union [] (map lookupMeth meths)

        handleParentNode :: (AId, [AId]) -> DisjointRulesDB ->
                            DisjointRulesDB
        handleParentNode (parentId, uses) dmap =
            let handleUse :: AId -> DisjointRulesDB -> DisjointRulesDB
                handleUse useId dmap =
                    let child_disjoints = map (qualifyChildId inst)
                                              (findDisjointChildRules useId)
                        parent_disjoints = findDisjointParentRules useId
                        disjoints = child_disjoints ++ parent_disjoints
                        edges = [(parentId, S.fromList disjoints)] ++
                                [(d, S.singleton parentId) | d <- disjoints]
                    in  M.unionWith S.union (M.fromListWith S.union edges) dmap
            in  foldr handleUse dmap uses
    in
        foldr handleParentNode start_comb_map (M.toList flat_use_map)


combineSchedRuleRelDB :: String -> [(SchedNode,[SchedNode])] -> S.Set AId ->
                         RuleRelationMap -> RuleRelationMap ->
                         RuleRelationMap
combineSchedRuleRelDB inst parent_use_map child_meth_set parent_map child_map =
    let
        isMethId i = i `S.member` child_meth_set

        -- combine sched and exec nodes of parent rules and
        -- remove uses of sched node (RDY signals) and flatten to just AId
        flat_use_map =
            let convEdge (snode, ns) =
                    (getSchedNodeId snode,
                     map getSchedNodeId (filter (not . isSchedNode) ns))
                flat_edges = map convEdge parent_use_map
            in  foldr (uncurry (M.insertWith union)) M.empty flat_edges

        -- reverse to make it a map from child Id to parent uses
        rev_flat_use_map = reverseMap flat_use_map

        -- make a new set of edges (with possible duplicates) by qualifying
        -- children IDs and replacing methods with parent rules that call them

        expandMeth i =
            if (isMethId i)
            then case (M.lookup i rev_flat_use_map) of
                   Nothing -> []
                   Just parent_ns -> parent_ns
            else [qualifyChildId inst i]

        makePairs i1s i2s = [ (i1, i2) | i1 <- i1s, i2 <- i2s ]

        new_map_pairs =
            let
                expandFn ((i1, i2), rri) =
                    let qual_rri = qualifyChildRuleRelationInfo inst rri
                        ks = makePairs (expandMeth i1) (expandMeth i2)
                    in  [ (k, qual_rri) | k <- ks ]
            in
                concatMap expandFn (M.toList child_map)

    in
        map_insertManyWith unionRuleRelationInfo new_map_pairs parent_map


combineSchedConflicts :: String -> [(SchedNode,[SchedNode])] -> S.Set AId ->
                         ConflictMap -> ConflictMap -> ConflictMap
combineSchedConflicts inst parent_uses child_meth_set parent_cs child_cs =
    let
        -- start by adding all conflicts in the child list to the parent list,
        -- which requires qualifying all the conflicts of the child
        -- (but don't add conflicts from or to methods!)
        isMethId i = i `S.member` child_meth_set
        child_edges = M.toList child_cs
        child_rule_edges =
            let -- first remove edges from method nodes
                edges' = filter (not . isMethId . fst) child_edges
            in  -- then remove any ingoing nodes
                map (\ (n,ns) -> (n, filter (not . isMethId) ns)) edges'
        -- qualify the remaining edges
        qual_child_edges = qualifyChildConflictGraph inst child_rule_edges
        -- add them to the parent
        start_comb_cs = M.union (M.fromList qual_child_edges) parent_cs

        -- for finding incoming edges, reverse the child list
        -- XXX are we constructing this more than once, if we instantiate
        -- XXX the same module multiple times?
        rev_child_cmap = reverseConflictMap child_cs

        -- XXX until rules can block methods, this is empty
        findBlockers :: AId -> [AId]
        findBlockers methId = []

        findBlockees :: AId -> [AId]
        findBlockees methId =
            case (M.lookup methId rev_child_cmap) of
                Nothing -> []
                    -- value methods will not be found, so don't error
                    --internalError ("findBlockees: " ++ ppReadable methId)
                Just ns -> ns
                    -- don't reintroduce edges to methods
                    -- XXX can't happen because method conflicts are
                    -- XXX annotated and not in the conflicts list
                    --filter (not . isMethId) ns

        -- for each use of a given node in the parent schedule,
        -- we do two things:
        --   * If there are any conflicts which block the used method
        --     (not possible until rules can be more urgent), we add those
        --     blockers to the parent rule's list.
        --   * If there are any rules which are blocked by the method,
        --     they now have to be blocked by all the parent rules which
        --     use the method.
        -- XXX does it matter if the parent node is a sched or exec node?
        -- XXX Can ignore uses in sched nodes, since they are only value
        -- XXX methods, and so any blocker would show up in the RDY
        -- XXX (that is, for now value methods don't have a CF/WF, and
        -- XXX don't appear in the conflicts in the schedule).

        handleParentNode :: (SchedNode, [SchedNode]) -> ConflictMap ->
                            ConflictMap
        -- XXX ignore sched nodes as described above
        handleParentNode (Sched _, _) cmap = cmap
        handleParentNode (Exec parentId, uses) cmap =
            let
                handleUse :: SchedNode -> ConflictMap -> ConflictMap
                -- XXX ignore sched node as described above
                handleUse (Sched _) cmap = cmap
                handleUse (Exec useId) cmap =
                    let outs = findBlockers useId
                        q_outs = map (qualifyChildId inst) outs
                        ins = findBlockees useId
                        q_ins = map (qualifyChildId inst) ins
                        edges = [(parentId, q_outs)] ++
                                [(q_in, [parentId]) | q_in <- q_ins]
                        trace_dump =
                            if (trace_mergesched)
                            then trace("combine conflicts: (pnode,use) = " ++
                                       ppReadable (parentId,useId)) $
                                 trace("  ins: " ++ ppReadable ins) $
                                 trace("  outs: " ++ ppReadable outs)
                            else id
                    in
                        trace_dump $
                        M.unionWith (++) (M.fromListWith (++) edges) cmap
            in  foldr handleUse cmap uses
    in
        foldr handleParentNode start_comb_cs parent_uses


combineSchedMap :: String -> [(SchedNode,[SchedNode])] -> S.Set AId ->
                   SchedMap -> SchedMap -> SchedMap
combineSchedMap inst parent_uses child_meth_set parent_smap child_smap =
    let
        -- start by adding all nodes in the child to the parent,
        -- which requires qualifying all the nodes of the child
        -- (but don't add edges from or to methods!)
        isMethSN sn = (getSchedNodeId sn) `S.member` child_meth_set
        child_edges = M.toList child_smap
        child_rule_edges =
            let -- first remove edges from method nodes
                edges' = filter (not . isMethSN . fst) child_edges
            in  -- then remove any ingoing nodes
                map (\ (n,ns) -> (n, filter (not . isMethSN) ns)) edges'
        -- qualify the remaining edges
        qual_child_edges = qualifyChildSchedGraph inst child_rule_edges
        start_comb_smap = M.union (M.fromList qual_child_edges) parent_smap

        -- for finding incoming edges, reverse the child map
        -- XXX are we constructing this more than once, if we instantiate
        -- XXX the same module multiple times?
        rev_child_smap = reverseSchedMap child_smap

        -- XXX maybe the best thing to do here is to first add all
        -- XXX edges from parent rules to methods they use.
        -- XXX *then* remove all methods, one at a time, by reconnecting
        -- XXX ingoing and outgoing nodes.
        -- XXX this allows for two rules to get an edge because two methods
        -- XXX had an edge, etc.

        -- find outgoing edges
        findOutEdges use_node =
            case (M.lookup use_node child_smap) of
                Nothing -> internalError ("findOutEdges")
                Just [] -> []
                Just ns ->
                    -- don't reintroduce edges to methods
                    filter (not . isMethSN) ns

        -- find ingoing edges
        findInEdges use_node =
            case (M.lookup use_node rev_child_smap) of
                Nothing -> internalError ("findInEdges: " ++ ppReadable (use_node, M.toList rev_child_smap))
                Just [] -> []
                Just ns ->
                    -- don't reintroduce edges to methods
                    filter (not . isMethSN) ns

        -- for each use of a given node in the parent schedule,
        -- figure out whether to use Sched or Exec node
        -- and lookup the outgoing edges and add them to the parent schedule
        handleParentNode :: (SchedNode, [SchedNode]) -> SchedMap -> SchedMap
        handleParentNode (pnode, uses) sched_map =
            let
                handleUse :: SchedNode -> SchedMap -> SchedMap
                handleUse use_node sched_map =
                    let outs = findOutEdges use_node
                        q_outs = map (qualifyChildSchedNode inst) outs
                        ins = findInEdges use_node
                        q_ins = map (qualifyChildSchedNode inst) ins
                        edges = [(pnode, q_outs)] ++
                                [(q_in, [pnode]) | q_in <- q_ins]
                        trace_dump =
                            if (trace_mergesched)
                            then trace("pnode: " ++ ppReadable pnode) $
                                 trace("  uses: " ++ ppReadable use_node) $
                                 trace("  ins: " ++ ppReadable ins) $
                                 trace("  outs: " ++ ppReadable outs) $
                                 trace("  edges: " ++ ppReadable edges)
                            else id
                    in
                        trace_dump $
                        M.unionWith (++) (M.fromListWith (++) edges) sched_map
            in  foldr handleUse sched_map uses
    in
        foldr handleParentNode start_comb_smap parent_uses


-- from the submodule whose edges should be merged with this SchedNode.
-- (Note that we merge an Exec node of a parent rule with the Sched and
-- Exec for the methods that the rule calls, not just the Exec.  This is
-- to account for the possibility that the method is called conditionally
-- inside the rule, and so the rule body must execute to compute whether
-- the method is scheduled -- so the rule must execute before anything
-- which depends on the scheduling of the method, such as the scheduling
-- of a less-urgent conflicting rule.)
findUses :: ParentUseMap -> RdyMap -> String -> SchedNode -> [SchedNode]
findUses use_map rdy_map inst snode =
    let rId = getSchedNodeId snode
        (pred_uses, body_uses) = findParentUses use_map (rId, inst)
        convertUseToNode mId = if (isRdyId mId)
                               then [Sched (findRdyMeth rdy_map mId)]
                               else [Sched mId, Exec mId] -- see comment
        uses = if (isSchedNode snode)
               then pred_uses
               else body_uses
    in  concatMap convertUseToNode uses


-- ===============
-- Rather than hardcode the remove of fs_rdy to get the the Id for which
-- a ready method is associated, we can create an authoritative map by
-- looking at the def references of the individual methods.

type RdyMap = M.Map AId AId

mkRdyMap :: ABinModInfo -> RdyMap
mkRdyMap abi =
    let apkg = abmi_apkg abi
        ifcs = apkg_interface apkg
        -- clocks and resets don't have Rdy methods
        mkPair (AIClock {}) = []
        mkPair (AIReset {}) = []
        mkPair ifc =
            let name = aif_name ifc
                pred_e = aIfacePred ifc
            in  if (isRdyId name)
                then [] -- Rdy methods don't have Rdy methods
                else case (pred_e) of
                         (ASDef _ pred_i) -> [(pred_i, name)]
                         (ASInt {})       -> []
                         _ -> internalError
                                ("mkRdyMap: pred is not a def or const: " ++
                                 ppReadable (name, pred_e))
    in  M.fromList $ concatMap mkPair ifcs

-- This takes a Rdy Id and returns the Id of the method for which it
-- is the Rdy.
findRdyMeth :: RdyMap -> AId -> AId
findRdyMeth rdy_map rdyId =
    case M.lookup rdyId rdy_map of
        Just mId -> mId
        Nothing -> internalError ("SimExpand.findRdyMeth: cannot find " ++
                                  ppReadable rdyId ++
                                  ppReadable (M.toList rdy_map))


-- ===============
-- Functions for qualifying Ids in data from a submodule with its instance
-- so that it will not clash when added into the parent module's data.

-- Qualify an Id by using the qualifier field of the Id,
-- leaving the base identifier unchanged.
-- This allows us to extract the base Id and manipulate it, independent
-- of the qualifier (like adding "CAN_FIRE_" to a rule Id).

-- Hierarchy is indicated with "." between the instance names,
-- so if there is already a qualifier, add the instance in front with dot.
-- XXX what happens if there's a dot in an escaped name? "\foo.bar"

qualifyChildId :: String -> AId -> AId
qualifyChildId inst i =
    let q_str = getIdQualString i
        q_str' = if (q_str == "")
                 then inst
                 else inst ++ "." ++ q_str
    in  setIdQualString i q_str'



-- Functions to qualify Ids in CombSchedInfo data

qualifyChildSchedNode :: String -> SchedNode -> SchedNode
qualifyChildSchedNode inst (Sched i) = (Sched (qualifyChildId inst i))
qualifyChildSchedNode inst (Exec i) = (Exec (qualifyChildId inst i))

qualifyChildSchedGraph :: String -> [(SchedNode,[SchedNode])] ->
                          [(SchedNode,[SchedNode])]
qualifyChildSchedGraph inst edges =
    let qualifyEdge (n, ns) = (qualifyChildSchedNode inst n,
                               map (qualifyChildSchedNode inst) ns)
    in  map qualifyEdge edges

qualifyChildConflictGraph :: String -> [(AId,[AId])] -> [(AId,[AId])]
qualifyChildConflictGraph inst edges =
    let qualifyEdge (i, is) = (qualifyChildId inst i,
                               map (qualifyChildId inst) is)
    in  map qualifyEdge edges

qualifyChildDRDBGraph :: String -> [(AId,[AId])] -> [(AId,[AId])]
qualifyChildDRDBGraph inst edges =
    let qualifyEdge (r, rs) = (qualifyChildId inst r,
                               map (qualifyChildId inst) rs)
    in  map qualifyEdge edges

qualifyChildDomainId :: String -> DomainId -> DomainId
qualifyChildDomainId inst (i,d) = (qualifyChildId inst i, d)

qualifyChildDomainInfo :: String -> DomainInfo -> DomainInfo
qualifyChildDomainInfo inst dinfo =
    let qualifyClocks = map (qualifyChildAClock inst)
        qualifyDomains = map (qualifyChildDomainId inst)
        qualifyRules =
            let qualifyRule rule_id = qualifyChildId inst rule_id
            in  map qualifyRule
        qualifyPrims =
            let qualifyPrim (prim_id, (clk_arg, aclk)) =
                    (qualifyChildId inst prim_id,
                     (clk_arg, qualifyChildAClock inst aclk))
            in  map qualifyPrim
        qualifyResets = mapFst (qualifyChildId inst)
        qualifyOutputClks = mapSnd (qualifyChildAClock inst)
        qualifyClkSubsts =
            let qualSubst (a,b) = (qualifyChildAClock inst a,
                                   qualifyChildAClock inst b)
            in  map qualSubst
    in  DomainInfo {
            di_clocks               = qualifyClocks (di_clocks dinfo),
            di_domains              = qualifyDomains (di_domains dinfo),
            di_rules                = qualifyRules (di_rules dinfo),
            di_clock_crossing_rules = qualifyRules (di_clock_crossing_rules dinfo),
            di_prims                = qualifyPrims (di_prims dinfo),
            di_prim_resets          = qualifyResets (di_prim_resets dinfo),
            di_output_clocks        = qualifyOutputClks (di_output_clocks dinfo),
            di_clock_substs         = qualifyClkSubsts (di_clock_substs dinfo)
        }

-- XXX alternatively, we can declare QualifiedAClock,
-- XXX to be a qualifier plus the underlying AClock ?
qualifyChildAClock :: String -> AClock -> AClock
-- This is called on substitution pairs where the value might be "noClock"
-- instead of a port, so don't call "qualifyChildOsc" in that situation.
qualifyChildAClock inst aclk | isNoClock aclk = aclk
qualifyChildAClock inst (AClock osc gate) =
    AClock (qualifyChildOsc inst osc) (qualifyChildGate inst gate)

qualifyChildOsc :: String -> AExpr -> AExpr
qualifyChildOsc inst (ASPort t pid) =
    (ASPort t (qualifyChildId inst pid))
qualifyChildOsc inst e =
    internalError ("qualifyChildOsc: unexpected expr " ++
                   ppReadable e)

qualifyChildGate :: String -> AExpr -> AExpr
qualifyChildGate inst (AMGate t oid cid) =
    (AMGate t (qualifyChildId inst oid) cid)
qualifyChildGate inst (ASPort t g) = (ASPort t (qualifyChildId inst g))
qualifyChildGate inst e | isTrue e = e
qualifyChildGate inst e =
    internalError ("qualifyChildGate: unexpected expr " ++
                   ppReadable e)


qualifyChildRuleRelationInfo :: String -> RuleRelationInfo -> RuleRelationInfo
qualifyChildRuleRelationInfo inst rri =
    RuleRelationInfo {
        mCF     = fmap (qualifyChildConflicts inst) (mCF rri),
        mSC     = fmap (qualifyChildConflicts inst) (mSC rri),
        mRes    = fmap (qualifyChildConflicts inst) (mRes rri),
        mCycle  = fmap (qualifyChildConflicts inst) (mCycle rri),
        mPragma = fmap (qualifyChildConflicts inst) (mPragma rri),
        mArb    = fmap (qualifyChildConflicts inst) (mArb rri)
    }

qualifyChildConflicts :: String -> Conflicts -> Conflicts
qualifyChildConflicts inst (CUse mpairs) =
    let mapFn (m1, m2) = (qualifyChildMethodId inst m1,
                          qualifyChildMethodId inst m2)
    in  CUse (map mapFn mpairs)
qualifyChildConflicts inst (CCycle rIds) =
    CCycle (map (qualifyChildId inst) rIds)
qualifyChildConflicts inst c@(CResource mId) =
    CResource (qualifyChildMethodId inst mId)
qualifyChildConflicts inst c@(CMethodsBeforeRules) = c
qualifyChildConflicts inst c@(CUserEarliness _) = c
qualifyChildConflicts inst c@(CUserAttribute _) = c
qualifyChildConflicts inst c@(CUserPreempt _) = c
qualifyChildConflicts inst c@(CArbitraryChoice) = c
qualifyChildConflicts inst c@(CFFuncArbitraryChoice) = c

qualifyChildMethodId :: String -> MethodId -> MethodId
qualifyChildMethodId inst (MethodId objId methId) =
    MethodId (qualifyChildId inst objId) methId


-- ===============
-- Functions for creating the maps in SimPackage

mkDefMap :: [ADef] -> DefMap
mkDefMap ds = M.fromList $ map (\d -> (adef_objid d,d)) ds

mkAVInstMap :: [AVInst] -> AVInstMap
mkAVInstMap avis = M.fromList $ map (\inst -> (avi_vname inst, inst)) avis

mkMethodOrderMap :: [AVInst] -> MethodOrderMap
mkMethodOrderMap avis =
    let mkMethodOrderSet avi =
            S.fromList $ sSB (methodConflictInfo (vSched (avi_vmi avi)))
    in  M.fromList $ map (\avi -> (avi_vname avi, mkMethodOrderSet avi)) avis


-- ===============
-- Data and functions for creating method use maps

-- the code for creating the map is similar to AUses.aRuleUseMap,
-- but this creates the data structure that's better here,
-- and we choose to re-compute the info to both be sure that it's
-- up-to-date and to not have to write the info the .ba file

-- ---------------

-- map from a submod instance name to a map from each rule/method in
-- the parent module to uses in the child module (pred uses, body uses)
type ParentUseModMap = M.Map String ParentUseMap
-- given (ruleId, instId), return the (sched uses, exec uses)
-- of that rule/method on that submodule instance
type ParentUseMap = M.Map (AId, String) Uses
-- The uses by a rule/method are (sched uses, exec uses)
type Uses = ([AId], [AId])

findParentUseMap :: ParentUseModMap -> String -> ParentUseMap
findParentUseMap pumod_map mod =
    case M.lookup mod pumod_map of
        Just pumap -> pumap
        Nothing -> internalError ("SimExpand.findParentUseMap: cannot find " ++
                                  mod)

findParentUses :: ParentUseMap -> (AId, String) -> Uses
findParentUses use_map idx =
    case M.lookup idx use_map of
        Just uses -> uses
        Nothing -> -- no entry means there are no uses of that rule with
                   -- that module, so return empty uses
                   -- XXX if we wanted some sanity checking, we could have
                   -- XXX put in empty entries; but it would also slow down
                   -- XXX lookup
                   ([], [])
{-
             internalError ("SimExpand.findParentUses: cannot find " ++
                                  ppReadable idx ++
                                  ppReadable (M.toList use_map))
-}

-- ---------------

mkParentUseModMap :: [(String, ABinModInfo)] -> ParentUseModMap
mkParentUseModMap abis =
    let edges = [ (mod, mkParentUseMap abi) | (mod, abi) <- abis ]
    in  M.fromList edges

mkParentUseMap :: ABinModInfo -> ParentUseMap
mkParentUseMap parent_abi =
    let apkg = abmi_apkg parent_abi
        local_defs = apkg_local_defs apkg
        ifcs = apkg_interface apkg
        rs = apkg_rules apkg

        -- definitions of the value methods in the interface
        ifc_defs = [d | (AIDef { aif_value = d }) <- ifcs] ++
                   [d | (AIActionValue { aif_value = d }) <- ifcs]
        defs = ifc_defs ++ local_defs
        defUseMap = M.fromList [(d, eDomain defUseMap e) | ADef d _ e _<- defs]

        use_infos = (concatMap cvtIfc ifcs) ++ (map cvtARule rs)

        -- This is a map from ruleId to uses on all submodules
        raw_use_pairs = [ (rId, raw_uses)
                            | uinfo <- use_infos,
                              let rId = user_name uinfo,
                              let raw_uses = rUses defUseMap uinfo ]

        -- convert a list of raw uses into a map for pairs (rId,inst)
        cvtRawUses (rId, (pred_raw_uses, body_raw_uses)) map_so_far =
            let
                -- function for adding uses to an existing list
                -- (the 2nd pair will be shorted, so start with it)
                comb (as1, bs1) (as2, bs2) = ((as2 ++ as1), (bs2 ++ bs1))

                cvtOnePredRawUse (inst,meth) m =
                    M.insertWith comb (rId, getIdString inst) ([meth],[]) m
                cvtOneBodyRawUse (inst,meth) m =
                    M.insertWith comb (rId, getIdString inst) ([],[meth]) m

                map_with_pred_uses =
                    foldr cvtOnePredRawUse map_so_far pred_raw_uses
                map_with_all_uses =
                    foldr cvtOneBodyRawUse map_with_pred_uses body_raw_uses
            in
                map_with_all_uses

        rUseMap = foldr cvtRawUses M.empty raw_use_pairs
    in
        rUseMap


-- ---------------

-- Returns the (pred uses, body uses) for a given rule/method useinfo.
-- A use is a method Id on a particular instance (instId, methId).
rUses :: M.Map AId [(AId,AId)] -> UseInfo -> ([(AId,AId)], [(AId,AId)])
rUses m (UseInfo _ pred_reads body_reads body_writes) =
    let
        body_action_uses = mergeUses $ map (aUses m) body_writes
        body_read_uses = mergeUses $ map (eDomain m) body_reads
        pred_read_uses = mergeUses $ map (eDomain m) pred_reads
    in
        (pred_read_uses, body_action_uses `union` body_read_uses)

mergeUses :: [[(AId, AId)]] -> [(AId, AId)]
mergeUses = stableOrdNub . concat

-- Returns the method uses in an action.
-- A use is a method Id on a particular instance (instId, methId)
aUses :: M.Map AId [(AId,AId)] -> AAction -> [(AId,AId)]
aUses m a@(ACall i mi es) =
    [(i, unQualId mi)] ++ mergeUses (map (eDomain m) es)
aUses m a@(AFCall i _ _ es isAssump) =
    if isAssump then [] else mergeUses $ map (eDomain m) es
aUses m a@(ATaskAction i _ _ _ es _ _ isAssump) =
    if isAssump then [] else mergeUses $ map (eDomain m) es

-- Returns the method uses in an expression.
-- A use is a method Id on a particular instance (instId, methId)
eDomain :: M.Map AId [(AId,AId)] -> AExpr -> [(AId,AId)]
eDomain m (APrim _ _ _ es) = mergeUses $ map (eDomain m) es
eDomain m e@(AMethCall _ i mi es) =
    mergeUses ([(i, unQualId mi)] : map (eDomain m) es)
-- don't count the return value uses of actionvalue, only the action part
eDomain m (AMethValue _ _ _) = []
eDomain m (ATupleSel _ e _) = eDomain m e
eDomain m (ATuple _ es) = mergeUses $ map (eDomain m) es
eDomain m (ANoInlineFunCall _ _ _ es) = mergeUses $ map (eDomain m) es
eDomain m (AFunCall _ _ _ _ es) = mergeUses $ map (eDomain m) es
eDomain _ e@(ASPort _ i) = []
eDomain _ e@(ASParam _ i) = []
eDomain m (ASDef _ d) = M.findWithDefault err d m
    where err = internalError $
                "SimExpand.eDomain: no definition for " ++ ppReadable d ++
                    ppReadable (M.toList m)
eDomain _ (ASInt _ _ _) = []
eDomain _ (ASReal _ _ _) = []
eDomain _ (ASStr _ _ _) = []
eDomain _ (ASAny _ _) = []
-- the uses are counted on the action side
eDomain _ (ATaskValue { }) = []
eDomain _ e@(ASClock { }) =
    internalError ("SimExpand.eDomain unexpected clock" ++ ppReadable e)
eDomain _ e@(ASReset { }) =
    internalError ("SimExpand.eDomain unexpected reset" ++ ppReadable e)
eDomain _ e@(ASInout { }) =
    internalError ("SimExpand.eDomain unexpected inout" ++ ppReadable e)
eDomain _ (AMGate { }) = []
eDomain _ e@(AGenFor {}) =
    internalError ("SimExpand.eDomain unexpected AGenFor: " ++ ppReadable e)

-- ---------------

-- extract from a rule or method:
--  (predicate reads, body reads, body actions)

data UseInfo = UseInfo { user_name :: AId
                       , pred_reads :: [AExpr]
                       , body_reads :: [AExpr]
                       , body_actions :: [AAction]
                       }

cvtARule :: ARule -> UseInfo
cvtARule (ARule rId _ _ _ rPred rActs _ rOrig) = UseInfo
    { user_name = rId
    , pred_reads = [rPred]
    , body_reads = []
    , body_actions = rActs
    }

cvtIfc :: AIFace -> [UseInfo]
cvtIfc (AIAction _ _ ifPred ifId ifRs _) =
    -- note that if we had used cvtIfc from AUses, we wouldn't
    -- have been able to distinguish pred reads from non-pred reads
    [(UseInfo rId [ifPred, rPred] [] rActs)
        | (ARule rId _ _ _ rPred rActs _ _) <- ifRs]
cvtIfc (AIActionValue _ _ ifPred ifId ifRs (ADef dId t _ _) _) =
    -- similar to converting an action, but include the return value
    -- in the body value uses of each split rule
    -- (note that, if the method body is not split into multiple
    -- rule, dId and rId will be the same)
    [(UseInfo rId [ifPred, rPred] [dExpr] rActs)
        | (ARule rId _ _ _ rPred rActs _ _) <- ifRs]
        where dExpr = ASDef t dId
cvtIfc (AIDef _ _ _ ifPred (ADef dId t _ _) _ _)
    | isRdyId dId = []
    | otherwise   = [(UseInfo dId [ifPred] [dExpr] [])]
        where dExpr = ASDef t dId
cvtIfc (AIClock {}) = []
cvtIfc (AIReset {}) = []
cvtIfc (AIInout {}) = []


-- ===============

getABI :: String -> [(String, ABinModInfo)] -> ABinModInfo
getABI mod abis =
    case (lookup mod abis) of
        Nothing -> internalError ("getABI: " ++ mod ++ "\n" ++
                                  ppReadable (map fst abis))
        Just x -> x

-- ===============

-- If the backend is Bluesim,
-- check that the package does not contain any features not supported
-- by the Bluesim backend:
-- - Inout not supported in the provided interface
-- - Inout not supported as a module argument
-- - Dynamic expressions for ports on submodule instantiations
--   (for this, we also inline the
-- Returns the package, possibly with submod port expressions inlined.
-- When compiling for Verilog, we just return the package, unchanged.
-- XXX Note that when the backend is not Bluesim, but the .ba file is not
-- XXX marked Verilog-only, then the following Bluesim-only checks
-- XXX could still be done, but would taint the .ba file to be
-- XXX Verilog-only and we would issue a warning.
-- The first argument is whether the backend is Bluesim
simCheckPackage :: ErrorHandle -> Bool -> APackage -> IO APackage
simCheckPackage errh False apkg = return apkg
simCheckPackage errh True apkg = do
    -- check for unsupported primitives (such as MCD)
    checkBluesimPrimitives errh apkg

    -- check for Inout in the ifc and the arguments
    checkInout errh apkg

    -- check for split methods
    checkSplitMethods errh apkg

    -- check for dynamic ports (and also inline submodule port/param exprs)
    apkg' <- simExpandParams errh apkg

    return apkg'

-- ----------

checkInout :: ErrorHandle -> APackage -> IO ()
checkInout errh apkg = do
    let pos = getPosition (apkg_name apkg)

    -- check for Inout in the ifc
    let inout_ifcs = [ i | (AIInout i _ _) <- apkg_interface apkg ]
        ifc_errs =
            if (null inout_ifcs)
            then []
            else [(pos, EBSimInoutIfc (map getIdString inout_ifcs))]

    -- check for Inout arguments
    let inout_args = [ i | (AAI_Inout i _) <- apkg_inputs apkg ]
        arg_errs =
            if (null inout_args)
            then []
            else [(pos, EBSimInoutArg Nothing (map getIdString inout_args))]

    -- report all the Inout errors together (rather than stop at the first)
    let errs = ifc_errs ++ arg_errs
    when (not (null errs)) $
        bsError errh errs

-- ----------

checkSplitMethods :: ErrorHandle -> APackage -> IO ()
checkSplitMethods errh apkg = do
    let pos = getPosition (apkg_name apkg)
        ifcs = apkg_interface apkg

    let split_methods =
            [ i | (AIAction { aif_name = i, aif_body = rs }) <- ifcs,
                  length rs > 1 ] ++
            [ i | (AIActionValue { aif_name = i, aif_body = rs }) <- ifcs,
                  length rs > 1 ]
    when (not (null split_methods)) $
        bsError errh
            [(pos, EBSimSplitMethods (map getIdString split_methods))]

-- ----------

simExpandParams :: ErrorHandle -> APackage -> IO APackage
simExpandParams errh apkg =
    let
        defs = apkg_local_defs apkg
        dmap = M.fromList [ (i, aSubst dmap e) | ADef i _ e _ <- defs ]
        port_ids = [ i | AAI_Port (i,_) <- apkg_inputs apkg ]

        inlineArg (Param {}, expr)     = aSubst dmap expr
        inlineArg (SizeParam {}, expr) = aSubst dmap expr
        inlineArg (Port {},  expr) = aSubst dmap expr
        inlineArg (_,        expr) = expr

        inlineArgs avi =
            let varginfo = vArgs (avi_vmi avi)
                es = avi_iargs avi
                es' = map inlineArg (zip varginfo es)
            in  avi { avi_iargs = es' }

        insts = apkg_state_instances apkg
        -- A package with size parameters is a template.  The arguments of
        -- its instances are inlined when it is specialized, where each
        -- definition is a constant.  Inlined here, a definition would be
        -- written to the .ba file once for each path that leads to it.
        isTemplate = not (null (apkg_size_params apkg))
        insts' = if isTemplate then insts else map inlineArgs insts
        apkg' = apkg { apkg_state_instances = insts' }

        -- whether an argument of a template is constant, with one answer
        -- for each definition
        constDefs = M.fromList [ (i, constVia e) | ADef i _ e _ <- defs ]
        constVia (ASDef _ i) = M.findWithDefault False i constDefs
        constVia (APrim { aprim_prim = op, ae_args = es }) = isConstOp op && all constVia es
        constVia (AFunCall _ _ fn False es) | fn == clog2FunName = all constVia es
        constVia e = isConstAExpr port_ids e
        isConstArg = if isTemplate then constVia else isConstAExpr port_ids

        emsgs = concatMap (checkInstArgs isConstArg) insts'
    in        if (null emsgs)
        then return apkg'
        else bsError errh emsgs


-- The first argument says whether an argument expression is constant.
-- (The ports to the parent module count as constant: we will check later
-- that they are.)
-- We also go ahead and do a (redundant) check that none of the submodule
-- arguments are Inout.
checkInstArgs :: (AExpr -> Bool) -> AVInst -> [EMsg]
checkInstArgs isConstArg avi =
    let
        inst_name = avi_vname avi
        iarg_pairs = getInstArgs avi
        -- the only clk/rst, if any, are the defaults.
        -- drop them and only consider the other arguments
        iarg_pairs_no_clk =
            filter (\ (i,e) -> not (isClock i || isReset i) ) iarg_pairs
        -- separate Inout from normal ports/params
        (iarg_pairs_inout, iarg_pairs_port_or_param) =
            partition (\ (i,e) -> isInout i ) iarg_pairs_no_clk

        getIArgNames ia_pairs =
            map (getIdString . getVArgInfoName . fst) ia_pairs

        -- Bluesim does not support Inout, so create errors
        inout_iarg_names = getIArgNames iarg_pairs_inout
        inout_iarg_errs =
            if (null iarg_pairs_inout)
            then []
            else [(getPosition inst_name,
                   EBSimInoutArg (Just (getIdString inst_name)) inout_iarg_names)]

        -- Bluesim does not support dynamic ports, so create errors
        dynamic_iarg_pairs =
            filter (not . isConstArg . snd) iarg_pairs_port_or_param
        -- the names of any ports with dynamic exprs
        dynamic_iarg_names = getIArgNames dynamic_iarg_pairs
        dynamic_iarg_errs =
            if (null dynamic_iarg_pairs)
            then []
            else [(getPosition inst_name,
                   EBSimDynamicArg (getIdString inst_name) dynamic_iarg_names)]

    in
        -- report as many at once
        inout_iarg_errs ++ dynamic_iarg_errs

-- ===============

-- Lift AIActionValue return values which are method calls
-- and any method return value which is a foreign call to
-- local defs.

makeMethodTemps :: APackage -> APackage
makeMethodTemps apkg =
  let (defs', iface') = cvt 1 (apkg_local_defs apkg) [] (apkg_interface apkg)
  in apkg { apkg_local_defs = defs', apkg_interface = iface' }
  where cvt _     defs iface [] = (defs, reverse iface)
        cvt seqNo defs iface (aif:aifs) =
          let (is_def, is_av) = case aif of
                                  (AIDef {})         -> (True,False)
                                  (AIActionValue {}) -> (False,True)
                                  otherwise          -> (False,False)
              v = aif_value aif
          in if is_def || is_av
             then case process is_av v (aif_name aif) seqNo of
                    (Just t@(ADef tid ty e props)) ->
                       let aid = adef_objid v
                           -- unclear if propagating the props is correct
                           new_def = (ADef aid ty (ASDef ty tid) props)
                           aif' = aif { aif_value = new_def }
                           in cvt (seqNo + 1) (t:defs) (aif':iface) aifs
                    Nothing -> cvt seqNo defs (aif:iface) aifs
             else cvt seqNo defs (aif:iface) aifs
        process is_av (ADef aid ty e@(AMethCall {}) props) name seqNo =
          if is_av
          then let tid = mkIdTempReturn is_av name seqNo
               in (Just (ADef tid ty e props))
          else Nothing
        process is_av (ADef aid ty e@(AFunCall {}) props) name seqNo =
          if (ae_isC e)
          then let tid = mkIdTempReturn is_av name seqNo
               in (Just (ADef tid ty e props))
          else Nothing
        process _ _ _ _ = Nothing


-- ===============
-- Convert noinline function uses into method calls on module instances

-- Assumes that noinline funcs are all top-level defs,
-- which aNoInline ensures.

-- Returns new defs (that call methods, not noinline functions)
-- and pairs of info for each instance (inst name, mod name)

getNoInlineInfo :: [ADef] -> ( [ADef], [(String, String)] )
getNoInlineInfo defs =
    let
        cvtDef (ADef di dt
                  (ANoInlineFunCall ft fi
                    (ANoInlineFun mod_name _ _ (Just inst_name))
                    es) props) =
            let
                pos = getPosition fi
                methId = mkId pos (mkFString (getIdBaseString fi))
                instId = mkId pos (mkFString inst_name)
                new_def = ADef di dt (AMethCall ft instId methId es) props
            in
                (new_def, Just (inst_name, mod_name))
        cvtDef def = (def, Nothing)

        (new_defs, maybe_inst_infos) = unzip (map cvtDef defs)

        noinline_instances = catMaybes maybe_inst_infos
    in
        (new_defs, noinline_instances)

dropNonPrimZeroWidthArgs :: AVInstMap -> [ADef] -> [ARule] -> [AIFace]
                         -> ([ADef], [ARule], [AIFace])
dropNonPrimZeroWidthArgs inst_map defs rules iface =
    (map dropDef defs, map dropRule rules, map dropIface iface)
  where
    isPrimInst obj =
        case M.lookup obj inst_map of
          Just avi -> isPrimitiveModule (getVNameString (vName (avi_vmi avi)))
          Nothing  -> False

    isNonZeroArg = isNonZeroSizedAType . aType

    dropArgs obj args =
        let args0 = map dropExpr args
        in if isPrimInst obj
           then args0
           else filter isNonZeroArg (concatMap argInputPorts args0)

    dropExpr (AMethCall t obj mid args) =
        AMethCall t obj mid (dropArgs obj args)
    dropExpr (APrim aid t op args) =
        APrim aid t op (map dropExpr args)
    dropExpr (ATuple t elems) =
        ATuple t (map dropExpr elems)
    dropExpr (ATupleSel t e idx) =
        ATupleSel t (dropExpr e) idx
    dropExpr (ANoInlineFunCall t i f args) =
        ANoInlineFunCall t i f (map dropExpr args)
    dropExpr (AFunCall t i f isC args) =
        AFunCall t i f isC (map dropExpr args)
    dropExpr (ASAny t mv) =
        ASAny t (fmap dropExpr mv)
    dropExpr e = e

    dropAction (ACall obj mid (cond:args)) =
        ACall obj mid (dropExpr cond : dropArgs obj args)
    dropAction act = mapAExprs dropExpr act

    dropDef d = d { adef_expr = dropExpr (adef_expr d) }

    dropRule r = r { arule_pred = dropExpr (arule_pred r)
                   , arule_actions = map dropAction (arule_actions r) }

    dropIface aif@(AIDef {}) =
        aif { aif_pred = dropExpr (aif_pred aif)
            , aif_value = dropDef (aif_value aif) }
    dropIface aif@(AIAction {}) =
        aif { aif_pred = dropExpr (aif_pred aif)
            , aif_body = map dropRule (aif_body aif) }
    dropIface aif@(AIActionValue {}) =
        aif { aif_pred = dropExpr (aif_pred aif)
            , aif_body = map dropRule (aif_body aif)
            , aif_value = dropDef (aif_value aif) }
    dropIface aif = aif


-- ===============

-- Extract the clock from a clock arg instantiation expr
getClkFromAExpr :: AExpr -> AClock
getClkFromAExpr (ASClock _ aclk) = aclk
getClkFromAExpr e = internalError ("SimExpand: getClkFromAExpr: " ++
                                   "not clock expr: " ++ ppReadable e)

isNoClock :: AClock -> Bool
isNoClock aclk = isFalse (aclock_osc aclk)

noClock :: AClock
noClock = AClock aFalse aFalse

{-
-- Given the expr for a clk, gate, or reset,
-- extract the port that the expr refers to
getPortId :: AExpr -> AId
getPortId (ASPort _ i) = i
getPortId e = internalError ("SimExpand getPortId: not a port: " ++ show e)

-- Alias for extracting an oscillator (in case the representation changes)
getOscId :: AExpr -> AId
getOscId = getPortId

-- Or get the oscillator Id in String form
getOscStr :: AExpr -> String
getOscStr = getIdString . getOscId

-- Alias for extracting a gate
getGateId :: AExpr -> AId
getGateId = getPortId

-- Or get the gate Id in String form
getGateStr :: AExpr -> String
getGateStr = getIdString . getGateId
-}

-- ===============

getWPropDomain :: AId -> WireProps -> ClockDomain
getWPropDomain i wprops =
    case (wpClockDomain wprops) of
        Just x -> x
        Nothing -> internalError ("getWPropDomain: " ++
                                  "rule/method with no clock: " ++
                                  ppReadable i)

-- ===============
-- check whether a module has a method which is required to be enabled
-- (so that Bluesim can reject simulating a design with always_enabled or
-- enabled_when_ready methods at the top-level)

hasEnabledMethod :: ABinModInfo -> Bool
hasEnabledMethod modInfo =
    let
        pps = abmi_pps modInfo
        apkg = abmi_apkg modInfo
        ifcs = apkg_interface apkg

        -- get just the methods with Action component
        getActionIfcs (AIAction { aif_name = i }) = [i]
        getActionIfcs (AIActionValue { aif_name = i }) = [i]
        getActionIfcs _ = []
        action_ifcs = concatMap getActionIfcs ifcs

        -- get just the pps for method enables
        isEnPragma (PPalwaysEnabled {}) = True
        isEnPragma (PPenabledWhenReady {}) = True
        isEnPragma _ = False
        en_pps = filter isEnPragma pps

        isEn i = (isAlwaysEn en_pps i) || (isEnWhenRdy en_pps i)
    in
        -- are any action methods required to be enabled
        (not (null en_pps)) && (any isEn action_ifcs)

-- ===============
-- Get the module arguments and parameters, so that Bluesim can reject
-- designs with top-level args.

getArgsAndParams :: ABinModInfo -> ([String],[String])
getArgsAndParams modInfo =
    let inputs = getAPackageInputs (abmi_apkg modInfo)
        params = filter (isParam . snd) inputs
        ports  = filter (isPort . snd) inputs
        params' = [ getIdBaseString i | (AAI_Port (i,_),_) <- params ]
        ports'  = [ getIdBaseString i | (AAI_Port (i,_),_) <- ports ]
    in (ports',params')

-- ===============
-- Bluesim Link-Time Template Specialization for Size-Parameterized Modules
--
-- Size-parameterized modules compile once to a parameterized `.ba` template.
-- At Bluesim link time (`bsc -sim -e topMod`), `instantiateTemplates` walks
-- the hierarchy from `topname`, discovers every reachable concrete
-- `(module, [size_arg_1, ...])` instantiation tuple, clones and specializes
-- each template into `<module>_s_<sizes>`, substitutes all symbolic `ASize`s
-- and `ASParam`s, and constant-folds primitive expressions so downstream
-- Bluesim passes (`SimPackageOpt`, `SimMakeCBlocks`, `SimCCBlock`) emit
-- width-specialized `tUInt8`/`tUInt32`/`tUInt64`/`tUWide` C++.

data InstState = InstState {
    is_mods    :: M.Map String (ABinModInfo, String),
    is_hier    :: HierMap,
    is_files   :: !ABinMap,
    is_origins :: M.Map String (String, [(String, Integer)]),
    is_errs    :: [EMsg]  -- accumulated in reverse discovery order
}

data SpecDefect
    = SDSymbolicVar ASize
    | SDUnreducedSize ASize
    | SDNegativeWidth Integer
    | SDZeroWidthPort String
    | SDNonCanonicalLit Position Integer Integer           -- pos, value, width
    | SDBadExtractBounds Position Integer Integer Integer  -- pos, hi, lo, src_width
    | SDNonPosLog Position
    | SDDivByZero Position
    | SDSurvivingClog2 Position
    | SDSurvivingGenFor Position

isGenForDef :: ADef -> Bool
isGenForDef (ADef _ _ (AGenFor {}) _) = True
isGenForDef _                         = False

-- a size is an unsigned 64-bit number, as in the parameters of the generated Verilog
maxSymSizeBound :: Integer
maxSymSizeBound = 1 `shiftL` 64

-- the Bluesim kernel counts bits in an unsigned int
maxBluesimWidth :: Integer
maxBluesimWidth = (1 `shiftL` 32) - 1

-- The widths of a specialization that Bluesim cannot hold.  Only the types are
-- looked at, so that no constant of such a width is built before the error.
tooWideSizes :: [AId] -> [Integer] -> APackage -> [Integer]
tooWideSizes ps vals apkg =
    let nameEnv = M.fromList (zip (map getIdBaseString ps) vals)
    in  stableOrdNub [ n | t <- findATypes (:[]) apkg
                         , SizeConst n <- aTypeSizes (substATypeSizes nameEnv t)
                         , n > maxBluesimWidth ]

evalSizeAExpr :: M.Map AId Integer -> M.Map AId AExpr -> AExpr -> Either String Integer
evalSizeAExpr env defMap = go S.empty
  where
    go _ (ASInt _ _ lit) = Right (ilValue lit)
    go _ (ASParam _ oid) =
        case M.lookup oid env of
          Just v  -> Right v
          Nothing -> Left ("unbound size parameter `" ++ getIdBaseString oid ++ "'")
    go vis (ASDef _ i)
      | S.member i vis = Left ("cyclic size parameter definition `" ++ getIdBaseString i ++ "'")
      | Just rhs <- M.lookup i defMap = go (S.insert i vis) rhs
      | otherwise = Left ("unknown definition `" ++ getIdBaseString i ++ "'")
    go vis (AFunCall _ _ fn False [arg]) | fn == clog2FunName = do
        v <- go vis arg
        if v <= 0
          then Left "$clog2 argument must be >= 1"
          else Right (log2 v)
    go vis (APrim _ _ PrimAdd es) = sum <$> mapM (go vis) es
    go vis (APrim _ _ PrimSub [a, b]) = do
        va <- go vis a
        vb <- go vis b
        -- TSub has no value below zero, also inside TMax or TMin
        if va < vb
          then Left ("subtraction " ++ show va ++ " - " ++ show vb ++ " is below zero")
          else Right (va - vb)
    go vis (APrim _ _ PrimMul es) = product <$> mapM (go vis) es
    go vis (APrim _ _ PrimQuot [a, b]) = do
        va <- go vis a
        vb <- go vis b
        if vb == 0 then Left "division by zero" else Right (va `quot` vb)
    go vis (APrim _ _ PrimRem [a, b]) = do
        va <- go vis a
        vb <- go vis b
        if vb == 0 then Left "remainder by zero" else Right (va `rem` vb)
    go vis (APrim _ _ PrimSL [a, b]) = do
        va <- go vis a
        vb <- go vis b
        if vb < 0 || vb >= 64
          then Left ("shift amount " ++ show vb ++ " is out of range [0, 63]")
          else Right (va `shiftL` fromInteger vb)
    go vis (APrim _ _ PrimIf [c, t, f]) = do
        vc <- go vis c
        if vc /= 0 then go vis t else go vis f
    go vis (APrim _ _ PrimULT [a, b]) =
        (\x y -> if x < y then 1 else 0) <$> go vis a <*> go vis b
    go vis (APrim _ _ PrimULE [a, b]) =
        (\x y -> if x <= y then 1 else 0) <$> go vis a <*> go vis b
    go vis (APrim _ _ PrimEQ [a, b]) =
        (\x y -> if x == y then 1 else 0) <$> go vis a <*> go vis b
    go vis (APrim _ _ PrimBNot [a]) =
        (\x -> if x == 0 then 1 else 0) <$> go vis a
    go vis (APrim _ _ PrimZeroExt [a]) = go vis a
    go _ e = Left ("unsupported size parameter expression: " ++ ppReadable e)

instantiateTemplates ::
    ErrorHandle ->
    String ->
    HierMap ->
    InstModMap ->
    ABinMap ->
    [(String, (ABinModInfo, String))] ->
    IO ( [(String, (ABinModInfo, String))]
       , HierMap
       , InstModMap
       , ABinMap
       , M.Map String (String, [(String, Integer)])
       )
instantiateTemplates errh topname hiermap instmap filemap modinfos_used_by_name
  | all (\(_, (abi, _)) -> let p = abmi_apkg abi in
        null (apkg_size_params p) &&
        all (not . isGenForDef) (apkg_local_defs p) &&
        all (not . any isSizeParam . vArgs . avi_vmi) (apkg_state_instances p))
      modinfos_used_by_name =
      return (modinfos_used_by_name, hiermap, instmap, filemap, M.empty)
  | otherwise = do
      let orig_map = M.fromList modinfos_used_by_name
          top_entry = fromJustOrErr ("instantiateTemplates: topname not found: " ++ topname)
                                    (M.lookup topname orig_map)
          init_hier  = M.filterWithKey (\k _ -> not (k `M.member` orig_map)) hiermap
          init_state = InstState (M.singleton topname top_entry) init_hier filemap M.empty []
          addErrs es st = st { is_errs = reverse es ++ is_errs st }
          mkExtraErr pos cname pname =
              (pos, ESizeParamMismatch cname "extra size parameter argument (stale .ba file?)"
                      ("Module `" ++ cname ++ "' does not declare size parameter `" ++ pname ++ "'."))

          go :: Seq (String, M.Map AId Integer, ABinModInfo) -> InstState -> InstState
          go work st = case Seq.viewl work of
            EmptyL -> st
            (cur_name, parent_env, orig_cur_abi) :< rest_work
              | cur_name `M.member` is_hier st -> go rest_work st
              | otherwise ->
                  let (cur_abi, cur_ver) = fromJustOrErr ("instantiateTemplates: missing mod " ++ cur_name)
                                                         (M.lookup cur_name (is_mods st))
                      orig_apkg = abmi_apkg orig_cur_abi
                      cur_apkg  = abmi_apkg cur_abi
                      orig_def_map = M.fromList [ (i, e) | ADef i _ e _ <- apkg_local_defs orig_apkg ]
                      stepInst (st_acc, work_acc) inst_env def_map (orig_avi, spec_avi) =
                          let child_name = getVNameString (vName (avi_vmi orig_avi))
                              instPos    = getPosition (avi_vname orig_avi)
                              size_args  = [ (pn, e)
                                           | (SizeParam (VName pn), e) <- zip (vArgs (avi_vmi orig_avi)) (avi_iargs orig_avi) ]
                          in case M.lookup child_name orig_map of
                               Nothing -> ((st_acc, work_acc), spec_avi)
                               Just (child_abi, child_ver) ->
                                   let ps = apkg_size_params (abmi_apkg child_abi)
                                   in if null ps then
                                        if not (null size_args)
                                        then ((addErrs [ mkExtraErr instPos child_name pn | (pn, _) <- size_args ] st_acc,
                                               work_acc), spec_avi)
                                        else if child_name `M.member` is_mods st_acc then ((st_acc, work_acc), spec_avi)
                                        else ((st_acc { is_mods = M.insert child_name (child_abi, child_ver) (is_mods st_acc) },
                                               work_acc |> (child_name, M.empty, child_abi)), spec_avi)
                                      else specializeInst st_acc work_acc inst_env def_map size_args spec_avi child_name instPos child_abi child_ver ps
                      orig_inst_map = M.fromList [ (avi_vname avi, avi) | avi <- apkg_state_instances orig_apkg ]
                      stepSpecInst acc spec_avi = case M.lookup (avi_vname spec_avi) orig_inst_map of
                        Just orig_avi -> stepInst acc parent_env orig_def_map (orig_avi, spec_avi)
                        Nothing       -> stepInst acc M.empty M.empty (spec_avi, spec_avi)
                      ((st1, work1), insts') = L.mapAccumL stepSpecInst (st, rest_work) (apkg_state_instances cur_apkg)
                      func_pairs = [ (inst_name, mod_name)
                                   | ADef _ _ (ANoInlineFunCall _ _ (ANoInlineFun mod_name _ _ (Just inst_name)) _) _
                                       <- apkg_local_defs cur_apkg ]
                      stepFunc (st_acc, work_acc) (_, fn_mod) = case M.lookup fn_mod orig_map of
                        Just entry@(fn_abi, _) | not (fn_mod `M.member` is_mods st_acc) ->
                            (st_acc { is_mods = M.insert fn_mod entry (is_mods st_acc) }, work_acc |> (fn_mod, M.empty, fn_abi))
                        _ -> (st_acc, work_acc)
                      (st2, work2) = L.foldl' stepFunc (st1, work1) func_pairs
                      cur_abi' = cur_abi { abmi_apkg = cur_apkg { apkg_state_instances = insts' } }
                      submod_pairs = [ (getIdString (avi_vname avi), getVNameString (vName (avi_vmi avi))) | avi <- insts' ]
                      st3 = st2 { is_mods = M.insert cur_name (cur_abi', cur_ver) (is_mods st2)
                                , is_hier = M.insert cur_name (submod_pairs, func_pairs) (is_hier st2) }
                  in  go work2 st3

          specializeInst st_acc work_acc parent_env def_map size_args spec_avi child_name instPos child_abi child_ver ps =
              let size_arg_map = M.fromList size_args
                  (kept_vargs, kept_iargs) = unzip [ pair
                                                   | pair@(vai, _) <- zip (vArgs (avi_vmi spec_avi)) (avi_iargs spec_avi)
                                                   , not (isSizeParam vai) ]
                  misErr msg det = (instPos, ESizeParamMismatch child_name msg det)
                  evalOneParam p = let pn = getIdBaseString p in case M.lookup pn size_arg_map of
                    Nothing -> Left (misErr "missing size parameter argument (stale .ba file?)"
                                            ("Instantiation does not provide size parameter `" ++ pn ++ "'."))
                    Just e -> case evalSizeAExpr parent_env def_map e of
                      Left err -> Left (misErr ("could not evaluate size parameter `" ++ pn ++ "'") err)
                      Right v
                        | v < 0 -> Left (misErr ("negative value for size parameter `" ++ pn ++ "'")
                                                ("Evaluated " ++ pn ++ " = " ++ show v ++ ", which is negative."))
                        | v >= maxSymSizeBound ->
                            let mx = show (maxSymSizeBound - 1)
                            in  Left (misErr ("size parameter `" ++ pn ++ "' exceeds 64-bit limit")
                                             ("Evaluated " ++ pn ++ " = " ++ show v ++ ", which exceeds " ++ mx ++ "."))
                        | otherwise -> Right v
                  pnames = map getIdBaseString ps
                  pnames_set = S.fromList pnames
                  extra_errs = [ mkExtraErr instPos child_name pn | pn <- M.keys size_arg_map, S.notMember pn pnames_set ]
                  -- the wrapper lists the size parameters in the order of the module;
                  -- the same names in another order come from an older module file
                  arg_names = map fst size_args
                  order_errs = [ misErr "size parameter arguments in a different order (stale .ba file?)"
                                        ("Instantiation provides `" ++ intercalate ", " arg_names ++
                                         "'; the module declares `" ++ intercalate ", " pnames ++ "'.")
                               | S.fromList arg_names == pnames_set, arg_names /= pnames ]
                  res :: Either [EMsg] (InstState, Seq (String, M.Map AId Integer, ABinModInfo), AVInst)
                  res = do
                    let (param_errs, vals) = partitionEithers (map evalOneParam ps)
                    unless (null (param_errs ++ extra_errs ++ order_errs)) (Left (param_errs ++ extra_errs ++ order_errs))
                    let binds = zip (map getIdBaseString ps) vals
                        size_env = M.fromList (concat [ [(p, v), (unQualId p, v)] | (p, v) <- zip ps vals ])
                    -- The elaborated child is valid only for parameter values
                    -- that satisfy its numeric provisos.  The typechecker has
                    -- checked the instance against the provisos that the
                    -- child had when the parent was compiled.
                    unless (null (violatedConstraints size_env (abmi_size_constraints child_abi))) $
                        Left [misErr "size parameter values do not satisfy the numeric provisos of the module (stale .ba file?)"
                                     ("The numeric provisos of module `" ++ child_name ++ "' do not hold for " ++
                                      intercalate ", " [ pn ++ " = " ++ show v | (pn, v) <- binds ] ++ ".")]
                    let spec_name = child_name ++ "_s_" ++ intercalate "_" (map show vals)
                        origin = (child_name, binds)
                        clash why = Left [(instPos, ESizeSpecNameClash spec_name child_name why)]
                    case M.lookup spec_name orig_map of
                      Just (existing_abi, _) | null (apkg_size_params (abmi_apkg existing_abi)) ->
                          clash ("existing module `" ++ spec_name ++ "'")
                      _ -> return ()
                    when (isPrimitiveModule spec_name) (clash ("Bluesim primitive module `" ++ spec_name ++ "'"))
                    -- the schedule of the design is written to files of this name
                    when (spec_name == "model_" ++ topname)
                         (clash ("the schedule files of the top module `" ++ topname ++ "'"))
                    case M.lookup spec_name (is_origins st_acc) of
                      Just orig | orig /= origin -> clash ("specialization of module `" ++ fst orig ++ "'")
                      _ -> return ()
                    let avi' = spec_avi { avi_vmi = (avi_vmi spec_avi) { vName = VName spec_name, vArgs = kept_vargs }
                                        , avi_iargs = kept_iargs }
                    if M.member spec_name (is_mods st_acc) then Right (st_acc, work_acc, avi')
                    else do
                      case tooWideSizes ps vals (abmi_apkg child_abi) of
                        [] -> return ()
                        ns -> Left [ misErr "width exceeds the Bluesim limit"
                                            ("A value of the module would be " ++ show n ++ " bits wide; Bluesim supports at most " ++
                                             show maxBluesimWidth ++ " bits.")
                                   | n <- ns ]
                      let spec_abi = specializeABinModInfo spec_name ps vals child_abi
                          defects  = validateSpecialized (abmi_apkg child_abi)
                                                         (S.fromList (ps ++ map unQualId ps))
                                                         (abmi_apkg spec_abi)
                          (bug_msgs, user_msgs) = partitionEithers (map classifyDefect defects)
                          -- a defect can occur at several places of a module: one message for each text
                          inst_errs = [ (instPos, ESizeParamMismatch child_name summary det)
                                      | (summary, det) <- stableOrdNub user_msgs ]
                      -- a bad size can leave more than one kind of defect: report the user's first
                      unless (null inst_errs) (Left inst_errs)
                      unless (null bug_msgs) $
                          internalError ("SimExpand.validateSpecialized (" ++ spec_name ++ "): " ++
                                         intercalate "; " (stableOrdNub bug_msgs))
                      let child_env = M.fromList (concat [ [(p, v), (unQualId p, v)] | (p, v) <- zip ps vals ])
                          -- the template's file comes from the input map: is_files can
                          -- already hold a specialization under the template's name
                          files1 = maybe (is_files st_acc) (\f -> M.insert spec_name f (is_files st_acc))
                                         (M.lookup child_name filemap)
                          st1 = st_acc { is_mods = M.insert spec_name (spec_abi, child_ver) (is_mods st_acc)
                                       , is_files = files1, is_origins = M.insert spec_name origin (is_origins st_acc) }
                      Right (st1, work_acc |> (spec_name, child_env, child_abi), avi')
              in  case res of
                    Left errs          -> ((addErrs errs st_acc, work_acc), spec_avi)
                    Right (st1, w1, a) -> ((st1, w1), a)

          final_st = go (Seq.singleton (topname, M.empty, fst top_entry)) init_state

      when (not (null (is_errs final_st))) $ bsError errh (reverse (is_errs final_st))
      final_instmap <- either (bsError errh) return $ hierMapToInstModMap (is_hier final_st) topname
      let mods_list = M.toList (is_mods final_st)
      mapM_ (\(_, (abi, _)) -> evaluate (getIdFString (apkg_name (abmi_apkg abi)))) mods_list
      return (mods_list, is_hier final_st, final_instmap, is_files final_st, is_origins final_st)

-- Left: the text of an internal error.  Right: the summary and the detail of a G0130.
classifyDefect :: SpecDefect -> Either String (String, String)
classifyDefect def = case def of
    SDSymbolicVar sz -> Left ("surviving symbolic size variable: " ++ ppString sz)
    SDNegativeWidth w -> Left ("negative concrete width: " ++ show w)
    SDNonCanonicalLit _ v w -> Left ("non-canonical bit literal " ++ show v ++ " for width " ++ show w)
    SDSurvivingClog2 _ -> Left "unfolded $clog2 call after specialization"
    SDSurvivingGenFor _ -> Left "unexpanded AGenFor after specialization"
    SDUnreducedSize sz ->
        err "numeric type expression could not be reduced"
            ("Numeric type expression `" ++ ppString sz ++ "' could not be evaluated to a valid non-negative size.")
    SDZeroWidthPort desc ->
        err "zero-width port or signal"
            ("Specialization produced a zero-width " ++ desc ++ ", which is not supported by Bluesim specialization.")
    SDBadExtractBounds _ hi lo sw ->
        err "bit-slice bounds out of range"
            ("Bit-slice [" ++ show hi ++ ":" ++ show lo ++ "] is out of range for width " ++ show sw ++ ".")
    SDNonPosLog _ ->
        err "TLog operand must be >= 1"
            "Evaluated $clog2 argument is non-positive (<= 0)."
    SDDivByZero _ ->
        err "division or modulo by zero"
            "Evaluated divisor is 0."
  where err summary det = Right (summary, det)

apkgRootExprs :: APackage -> [AExpr]
apkgRootExprs apkg =
    [ e | (_, cs) <- apkg_clock_domains apkg, AClock o g <- cs, e <- [o, g] ] ++
    [ w | (_, AReset w) <- apkg_reset_list apkg ] ++
    findAExprs (:[]) (apkg_rules apkg) ++
    findAExprs (:[]) (apkg_interface apkg) ++
    -- findAExprs returns nothing for these three kinds of interface field
    [ e | AIClock { aif_clock = AClock o g } <- apkg_interface apkg, e <- [o, g] ] ++
    [ w | AIReset { aif_reset = AReset w } <- apkg_interface apkg ] ++
    [ w | AIInout { aif_inout = AInout w } <- apkg_interface apkg ] ++
    [ e | (po, _) <- apkg_proof_obligations apkg
        , e <- case po of { ProveEq e1 e2 -> [e1, e2]; ProveNotEq e1 e2 -> [e1, e2] } ]

validateSpecialized :: APackage -> S.Set AId -> APackage -> [SpecDefect]
validateSpecialized tmplApkg sizeParamSet apkg =
    findATypes checkType apkg ++
    concat [ checkSize sz | AAI_Inout _ sz <- apkg_inputs apkg ] ++
    zeroWidthDefects ++
    concatMap walkExpr (apkgRootExprs apkg ++ findAExprs (:[]) (apkg_local_defs apkg) ++ nonSizeInstExprs)
  where
    checkSize (SizeConst n) = [ SDNegativeWidth n | n < 0 ]
    checkSize s@(ASize t)
      | S.null (fTVars t) = [ SDUnreducedSize s ]
      | otherwise         = [ SDSymbolicVar s ]
    checkType = concatMap checkSize . aTypeSizes
    -- a size that is symbolic in the template and 0 in the specialization;
    -- a size that is 0 in the template itself is not a defect
    becameZeroSize tmplSz specSz = not (isConcreteSize tmplSz) && specSz == SizeConst 0
    becameZero tmplTy specTy = or (zipWith becameZeroSize (aTypeSizes tmplTy) (aTypeSizes specTy))
    methInputs ifc = case ifc of
                       AIDef {}         -> aif_inputs ifc
                       AIAction {}      -> aif_inputs ifc
                       AIActionValue {} -> aif_inputs ifc
                       _                -> []
    zeroWidthDefects =
        [ SDZeroWidthPort ("module input `" ++ getIdBaseString i ++ "'")
        | (AAI_Port (_, tmplTy), AAI_Port (i, specTy)) <- zip (apkg_inputs tmplApkg) (apkg_inputs apkg)
        , becameZero tmplTy specTy ] ++
        [ SDZeroWidthPort ("inout port `" ++ getIdBaseString i ++ "'")
        | (AAI_Inout _ tmplSz, AAI_Inout i specSz) <- zip (apkg_inputs tmplApkg) (apkg_inputs apkg)
        , becameZeroSize tmplSz specSz ] ++
        [ SDZeroWidthPort ("method argument `" ++ getIdBaseString i ++ "'")
        | (tmplIfc, specIfc) <- zip (apkg_interface tmplApkg) (apkg_interface apkg)
        , (tmplIn, specIn) <- zip (methInputs tmplIfc) (methInputs specIfc)
        , ((_, tmplTy), (i, specTy)) <- zip tmplIn specIn
        , becameZero tmplTy specTy ] ++
        [ SDZeroWidthPort ("method result `" ++ getIdBaseString (aif_name specIfc) ++ "'")
        | (tmplIfc, specIfc) <- zip (apkg_interface tmplApkg) (apkg_interface apkg)
        , (tmplTy, specTy) <- case (tmplIfc, specIfc) of
                                (AIDef { aif_value = tv }, AIDef { aif_value = sv }) -> [(adef_type tv, adef_type sv)]
                                (AIActionValue { aif_value = tv }, AIActionValue { aif_value = sv }) -> [(adef_type tv, adef_type sv)]
                                _ -> []
        , becameZero tmplTy specTy ] ++
        [ SDZeroWidthPort ("submodule port on instance `" ++ getIdBaseString (avi_vname specAvi) ++ "'")
        | (tmplAvi, specAvi) <- zip (apkg_state_instances tmplApkg) (apkg_state_instances apkg)
        , (tmplTy, specTy) <- zip (findATypes (:[]) tmplAvi) (findATypes (:[]) specAvi)
        , becameZero tmplTy specTy ]
    defMap = M.fromList [ (i, rhs) | ADef i _ rhs _ <- apkg_local_defs apkg ]
    resolveLit vis (ASDef _ i) | S.notMember i vis, Just rhs <- M.lookup i defMap =
        resolveLit (S.insert i vis) rhs
    resolveLit _ x = x
    walkExpr e = checkExpr e ++ concatMap walkExpr (aExprSubExprs e)
    checkExpr e = checkType (aType e) ++ case e of
      ASParam _ oid -> [ SDSymbolicVar (SizeVar oid) | S.member oid sizeParamSet ]
      ASInt oid (ATBit (SizeConst w)) lit ->
          [ SDNonCanonicalLit (getPosition oid) (ilValue lit) w | not (isCanonicalBitLit w (ilValue lit)) ]
      APrim oid _ op [_, d] | op `elem` [PrimQuot, PrimRem] ->
          case resolveLit S.empty d of
            ASInt _ (ATBit (SizeConst w)) l | maskToWidth w (ilValue l) == 0 ->
                [SDDivByZero (getPosition oid)]
            _ -> []
      APrim oid (ATBit (SizeConst out_w)) PrimExtract [src, hi, lo]
        | ATBit (SizeConst src_w) <- aType src ->
            let checkOne l = let v = ilValue l in [ SDBadExtractBounds (getPosition oid) v v src_w | v < 0 || v >= src_w ]
            in  case (hi, lo) of
                  (ASInt _ _ lhi, ASInt _ _ llo) ->
                      let (vhi, vlo) = (ilValue lhi, ilValue llo)
                      in  [ SDBadExtractBounds (getPosition oid) vhi vlo src_w
                          | vlo < 0 || vhi < vlo || vhi >= src_w || vhi - vlo + 1 /= out_w ]
                  (ASInt _ _ lhi, _) -> checkOne lhi
                  (_, ASInt _ _ llo) -> checkOne llo
                  _                  -> []
      AFunCall _ oid fn False args | fn == clog2FunName ->
          case map (resolveLit S.empty) args of
            [ASInt _ (ATBit (SizeConst w1)) l1] | maskToWidth w1 (ilValue l1) == 0 -> [SDNonPosLog (getPosition oid)]
            _ -> [SDSurvivingClog2 (getPosition oid)]
      AGenFor _ gv _ _ _ _ -> [SDSurvivingGenFor (getPosition gv)]
      _ -> []
    nonSizeInstExprs = [ expr | avi <- apkg_state_instances apkg
                              , (vai, expr) <- zip (vArgs (avi_vmi avi)) (avi_iargs avi), not (isSizeParam vai) ]

specializeABinModInfo :: String -> [AId] -> [Integer] -> ABinModInfo -> ABinModInfo
specializeABinModInfo spec_name ps vals abi =
    let fixedUnspec = if optUndet (abmi_flags abi) then Nothing else Just (unSpecTo (abmi_flags abi))
        apkg' = specializeAPackageWith spec_name fixedUnspec ps vals (abmi_apkg abi)
    -- The method and rule use maps of the schedule are read only when a module is
    -- compiled.  They keep the expressions of the template.
    in  abi { abmi_apkg = pruneDeadSpecDefs apkg'
            , abmi_size_constraints = [] }

pruneDeadSpecDefs :: APackage -> APackage
pruneDeadSpecDefs apkg =
    let defs = apkg_local_defs apkg
        exprRefs (ASDef _ i) = [i]
        exprRefs e           = concatMap exprRefs (aExprSubExprs e)
        defRefMap = M.fromList [ (i, exprRefs e) | ADef i _ e _ <- defs ]
        rootExprs = apkgRootExprs apkg ++ concatMap avi_iargs (apkg_state_instances apkg)
        keepRoots = [ i | ADef i _ _ _ <- defs, hasIdProp i IdP_keepEvenUnused || isKeepId i || isFire i || isMethId i ]
        bfs vis q = case Seq.viewl q of
          EmptyL -> vis
          x :< rest
            | S.member x vis -> bfs vis rest
            | otherwise      -> bfs (S.insert x vis)
                                    (L.foldl' (|>) rest (M.findWithDefault [] x defRefMap))
        liveSet = bfs S.empty (Seq.fromList (concatMap exprRefs rootExprs ++ keepRoots))
        pruned = apkg { apkg_local_defs = [ d | d@(ADef i _ _ _) <- defs, S.member i liveSet ] }
        -- a task call whose result is no longer used must not name the removed definition
        taskDefIds = S.fromList ([ i | ADef i _ (ATaskValue {}) _ <- apkg_local_defs pruned ] ++
                                 [ adef_objid v | AIActionValue { aif_value = v } <- apkg_interface pruned ])
        fixTemp a@(ATaskAction { ataskact_temp = Just t })
            | S.notMember t taskDefIds = a { ataskact_temp = Nothing }
        fixTemp a = a
    in  mapAActions fixTemp pruned

-- Specialize a template APackage at concrete values for its size parameters.
-- Local definitions are specialized once via a knot-tied lazy map, and
-- constant primitive operations fold through APrims.evalPrim, as in concrete
-- elaboration.  One fold differs on purpose: a signed right shift by at
-- least the width fills with the sign bit, as both simulators and the
-- parameterized Verilog do, where evalPrim gives 0.
specializeAPackageWith :: String -> Maybe String -> [AId] -> [Integer] -> APackage -> APackage
specializeAPackageWith spec_name fixedUnspec ps vals apkg = apkg'
  where
    valMap  = M.fromList (concat [ [(p, v), (unQualId p, v)] | (p, v) <- zip ps vals ])
    nameEnv = M.fromList (zip (map getIdBaseString ps) vals)
    envToNames eMap = M.union (M.mapKeys getIdBaseString eMap) nameEnv
    evalConcreteSz eMap sz =
        fromJustOrErr ("SimExpand.specializeAPackageWith: non-concrete gen size: " ++ ppReadable sz)
                      (concreteSize (substASizeByName (envToNames eMap) sz))
    specTypeWith eMap = substATypeSizes (envToNames eMap)
    specType = substATypeSizes nameEnv
    specIType = substITypeSizes nameEnv

    (gen_defs, norm_defs) = partition isGenForDef (apkg_local_defs apkg)
    base_dmap = M.fromList [ (i, specExpr e) | ADef i _ e _ <- norm_defs ]
    gen_spec_defs = concat [ unrollGenForWith valMap oid gf | ADef oid _ gf@(AGenFor {}) _ <- gen_defs ]
    spec_defs = tsortADefs (
        [ ADef i (specType ty) (M.findWithDefault (specExpr e) i base_dmap) props
        | ADef i ty e props <- norm_defs ] ++ gen_spec_defs)

    unrollGenForWith :: M.Map AId Integer -> AId -> AExpr -> [ADef]
    unrollGenForWith env outId (AGenFor _ gv len kind body lds) =
        case kind of
          AGKPack { agk_elem_w = ew } ->
              let (n, w) = (evalConcreteSz env len, evalConcreteSz env ew)
                  (ty, elemTy) = (ATBit (SizeConst (n * w)), ATBit (SizeConst w))
              in  if n <= 0 || w <= 0 then [ADef outId ty (mkSizedLit outId 0 0) []]
                  else case [ unrollLaneWithLocals outId k lds (M.insert gv k env) body | k <- [0 .. n - 1] ] of
                    [(lDefs0, e0)] -> lDefs0 ++ mkHoistedDefs outId ty e0
                    lanes ->
                        let isLit (ASInt {}) = True
                            isLit _          = False
                            lanePairs = [ (mkAuxId outId ("_lane_" ++ show k), ldsK, e)
                                        | (k, (ldsK, e)) <- zip [(0 :: Integer)..] lanes ]
                        in  if all (\(_, ldsK, e) -> null ldsK && isLit e) lanePairs
                            then [ADef outId ty (foldSpecPrim outId ty PrimConcat [ e | (_, _, e) <- reverse lanePairs ]) []]
                            else concat [ ldsK ++ mkHoistedDefs lid elemTy e | (lid, ldsK, e) <- lanePairs ] ++
                                 [ADef outId ty (foldSpecPrim outId ty PrimConcat [ ASDef elemTy lid | (lid, _, _) <- reverse lanePairs ]) []]
          AGKFold { agk_acc_var = accId, agk_acc_w = aw, agk_is_right = isRight,
                    agk_is_scan = isScan, agk_init = mIni, agk_base = mBase } ->
              let (n, w) = (evalConcreteSz env len, evalConcreteSz env aw)
                  accTy  = ATBit (SizeConst w)
                  hasInit = isJust mIni
                  initE = fromJustOrErr "SimExpand.unrollGenForWith AGenFor fold: missing init/base"
                                        (if hasInit then mIni else mBase)
              in  if w <= 0 then [ADef outId (ATBit (SizeConst 0)) (mkSizedLit outId 0 0) []]
                  else
                    let cId k = mkAuxId outId ("_c" ++ show k)
                        c0Def = mkHoistedDefs (cId (0 :: Integer)) accTy (specExprWith env initE)
                        stepDefs = concat
                            [ let accMap = M.singleton accId (ASDef accTy (cId (if hasInit then k else k - 1)))
                                  (emitLds, stepK) = unrollLaneWithLocals outId k (map (aSubst accMap) lds)
                                                       (M.insert gv k env) (aSubst accMap body)
                              in  emitLds ++ mkHoistedDefs (cId (if hasInit then k + 1 else k)) accTy stepK
                            | k <- [if hasInit then 0 else 1 .. n - 1] ]
                        outDef
                          | hasInit && isScan =
                              let outTy = ATBit (SizeConst ((n + 1) * w))
                                  cRefs = [ ASDef accTy (cId k) | k <- [0 .. n] ]
                              in  case cRefs of
                                    [r0] -> [ADef outId outTy r0 []]
                                    _    -> [ADef outId outTy (foldSpecPrim outId outTy PrimConcat (if isRight then cRefs else reverse cRefs)) []]
                          | otherwise = [ADef outId accTy (ASDef accTy (cId (if hasInit then n else n - 1))) []]
                    in  c0Def ++ stepDefs ++ outDef
      where
        mkAuxId oid suf = mkId (getPosition oid) (mkFString (getIdString oid ++ suf))
        mkHoistedDefs lid ty expr0 =
            let needsHoist (APrim _ t op _)
                  | op == PrimBuildArray = False
                  | op `elem` [PrimArrayDynSelect, PrimCase, PrimMux, PrimPriMux] = True
                  | ATBit (SizeConst sz) <- t, sz > 64 = True
                needsHoist _ = False
                goH isRoot e = case e of
                  APrim {}            -> stepH isRoot e
                  ATuple {}           -> stepH isRoot e
                  ATupleSel {}        -> stepH isRoot e
                  AFunCall {}         -> stepH isRoot e
                  ANoInlineFunCall {} -> stepH isRoot e
                  _                   -> return e
                stepH isRoot e = do
                  e' <- traverseAExprChildren (goH False) e
                  if not isRoot && needsHoist e' then do
                    (cnt, acc) <- get
                    let sid = mkAuxId lid ("_sub_" ++ show cnt)
                    put (cnt + (1 :: Int), ADef sid (aType e') e' [] : acc)
                    return (ASDef (aType e') sid)
                  else return e'
                (expr', (_, acc)) = runState (goH True expr0) (0, [])
            in  reverse acc ++ [ADef lid ty expr' []]
        unrollLaneWithLocals oid k laneLds envK laneBody =
            let isSimple e = case e of { ASInt {} -> True; ASDef {} -> True; ASPort {} -> True; ASParam {} -> True; _ -> False }
                tyK = specTypeWith envK
                stepL (sMap, cands) (ADef lid ty rhs _) =
                    let lidK = mkAuxId oid ("_l" ++ show k ++ "_" ++ getIdBaseString lid)
                        ty'  = tyK ty
                    in  case rhs of
                          AGenFor {} ->
                              (M.insert lid (ASDef ty' lidK) sMap, (lidK, ty', aSubst sMap rhs) : cands)
                          _ ->
                              let rhs' = specExprWith envK (aSubst sMap rhs)
                              in  if isSimple rhs' then (M.insert lid rhs' sMap, cands)
                                  else (M.insert lid (ASDef ty' lidK) sMap, (lidK, ty', rhs') : cands)
                (substMap, revCands) = L.foldl' stepL (M.empty, []) (tsortADefs laneLds)
                body' = specExprWith envK (aSubst substMap laneBody)
                candList = reverse revCands
                candRefMap = M.fromList [ (c, aVars r) | (c, _, r) <- candList ]
                liveCands = bfsReach (\x -> M.findWithDefault [] x candRefMap) (aVars body')
                emitCand (cid, cty, crhs) | S.member cid liveCands = case crhs of
                    AGenFor {} -> unrollGenForWith envK cid crhs
                    _          -> mkHoistedDefs cid cty crhs
                emitCand _ = []
            in  (concatMap emitCand candList, body')
    unrollGenForWith _ oid e =
        internalError ("SimExpand.unrollGenForWith: expected AGenFor: " ++ ppReadable (oid, e))

    resolveConst = go S.empty
      where
        go vis e@(ASDef _ i) | S.notMember i vis = case M.lookup i base_dmap of
          Just rhs@(ASInt {}) -> rhs
          Just rhs@(ASDef {}) -> go (S.insert i vis) rhs
          _                   -> e
        go _ e = e

    foldSpecPrim :: AId -> AType -> PrimOp -> [AExpr] -> AExpr
    foldSpecPrim oid ty' op args' =
        let expr' = APrim oid ty' op args'
            isBitLit (ASInt _ (ATBit (SizeConst _)) _) = True
            isBitLit _ = False
            foldBoolOp isAnn isId annBit idBit =
                let rargs = map resolveConst args'
                in  if any isAnn rargs then ASInt oid aTBool (ilBin annBit)
                    else case [ a | (a, r) <- zip args' rargs, not (isId r) ] of
                           [] -> ASInt oid aTBool (ilBin idBit); [x] -> x; xs -> APrim oid ty' op xs
        in  case (op, args') of
              (o, [e]) | o `elem` [PrimZeroExt, PrimSignExt, PrimTrunc], ty' == aType e -> e
              (o, [e]) | o `elem` [PrimZeroExt, PrimSignExt]
                       , ATBit (SizeConst w) <- ty', ATBit (SizeConst 0) <- aType e ->
                           mkSizedLit oid w 0
              (PrimTrunc, _) | ATBit (SizeConst 0) <- ty' -> mkSizedLit oid 0 0
              (PrimConcat, [x]) -> x
              (PrimConcat, _)
                | ATBit (SizeConst w) <- ty'
                , any ((== ATBitC 0) . aType) args' ->
                    case filter ((/= ATBitC 0) . aType) args' of
                      []  -> mkSizedLit oid w 0
                      [x] -> x
                      xs  -> foldSpecPrim oid ty' PrimConcat xs
              (PrimIf, [cond, thn, els]) -> case resolveConst cond of
                c | isTrue c -> resolveConst thn | isFalse c -> resolveConst els | otherwise -> expr'
              (PrimBAnd, _) -> foldBoolOp isFalse isTrue 0 1
              (PrimBOr,  _) -> foldBoolOp isTrue isFalse 1 0
              (PrimArrayDynSelect, [arrE, idx])
                | APrim _ _ PrimBuildArray elemEs <- resolveConst arrE
                , ASInt _ (ATBit (SizeConst widx)) lidx <- resolveConst idx ->
                    maybe (ASAny ty' Nothing) resolveConst
                          (listToMaybe (drop (fromInteger (maskToWidth widx (ilValue lidx))) elemEs))
              (PrimCase, idx : dflt : rest)
                | ASInt _ (ATBit (SizeConst widx)) lidx <- resolveConst idx ->
                    let target = maskToWidth widx (ilValue lidx)
                        step [] = Just (resolveConst dflt)
                        step (k : v : ps') = case resolveConst k of
                          ASInt _ (ATBit (SizeConst wk)) lk ->
                              if maskToWidth wk (ilValue lk) == target then Just (resolveConst v) else step ps'
                          _ -> Nothing
                        step _ = Nothing
                    in  fromMaybe expr' (step rest)
              (PrimExtract, [e', hi', lo']) ->
                  let (rhi, rlo) = (resolveConst hi', resolveConst lo')
                      truncIdx src_w idx
                        | ASInt _ _ lit <- idx, ilValue lit < 0 || ilValue lit >= src_w = idx
                        | ATBit (SizeConst idx_w) <- aType idx, let need_w = log2 src_w, idx_w > need_w =
                            if need_w == 0 then mkSizedLit defaultAId 0 0
                            else case idx of
                              ASInt ioid _ lit -> mkSizedLit ioid need_w (ilValue lit)
                              _ -> APrim defaultAId (ATBit (SizeConst need_w)) PrimExtract [idx, aNat (need_w - 1), aNat 0]
                        | otherwise = idx
                      specStatic out_w src_w hiE loE lhi llo =
                          let (vhi, vlo) = (ilValue lhi, ilValue llo)
                              slice_w = vhi - vlo + 1
                              sExt = APrim oid ty' PrimExtract [e', hiE, loE]
                          in  if vlo < 0 || vhi < vlo || vhi >= src_w then sExt
                              else if out_w <= 0 then mkSizedLit oid 0 0
                              else let (hiEff, hiE', wEff) = if slice_w > out_w
                                                             then (vlo + out_w - 1, aNat (vlo + out_w - 1), out_w)
                                                             else (vhi, aNat vhi, slice_w)
                                       loE' = aNat vlo
                                   in  case resolveConst e' of
                                         ASInt _ _ le -> case evalPrim PrimExtract [src_w, 32, wEff] [maskToWidth src_w (ilValue le), hiEff, vlo] of
                                           Right res -> mkSizedLit oid out_w res
                                           Left _    -> sExt
                                         _ -> let exact = if vlo == 0 && hiEff == src_w - 1 then e'
                                                          else APrim (if wEff == out_w then oid else defaultAId)
                                                                     (ATBit (SizeConst wEff)) PrimExtract [e', hiE', loE']
                                              in  if wEff < out_w then APrim oid ty' PrimZeroExt [exact] else exact
                  in  case (ty', aType e', rhi, rlo) of
                        (ATBit (SizeConst out_w), ATBit (SizeConst src_w), ASInt _ _ lhi, ASInt _ _ llo) ->
                            specStatic out_w src_w rhi rlo lhi llo
                        (_, ATBit (SizeConst src_w), _, _) | src_w > 0 ->
                            let (nhi, nlo) = (truncIdx src_w rhi, truncIdx src_w rlo)
                            in  case (ty', nhi, nlo) of
                                  (ATBit (SizeConst out_w), ASInt _ _ lhi, ASInt _ _ llo) -> specStatic out_w src_w nhi nlo lhi llo
                                  _ -> APrim oid ty' PrimExtract [e', nhi, nlo]
                        _ -> APrim oid ty' PrimExtract [e', rhi, rlo]
              _ | ATBit (SizeConst w) <- ty', let rargs = map resolveConst args', not (null rargs), all isBitLit rargs ->
                    let litPairs = [ (wk, maskToWidth wk (ilValue l)) | ASInt _ (ATBit (SizeConst wk)) l <- rargs ]
                        vals' = map snd litPairs
                    in  if w == 0 then mkSizedLit oid 0 0
                        else case op of
                          PrimConcat ->
                              mkSizedLit oid w (L.foldl' (\a (wk, v) -> shiftL a (fromInteger wk) + v) 0 litPairs)
                          PrimSRA | [v, shft] <- vals', shft >= w ->
                              mkSizedLit oid w (if w > 0 && testBit v (fromInteger (w - 1)) then (2 ^ w) - 1 else 0)
                          _ | op `elem` [PrimAdd, PrimAnd, PrimOr, PrimXor], (v0:vs) <- vals' ->
                                either (const expr') (mkSizedLit oid w) (foldM (\a v -> evalPrim op [w] [a, v]) v0 vs)
                            | Just ss <- getOpSizes op (APrim oid ty' op rargs)
                            , Right res <- evalPrim op ss vals' ->
                                if op `elem` [PrimEQ, PrimEQ3, PrimULE, PrimULT, PrimSLE, PrimSLT, PrimBNot]
                                then ASInt oid aTBool (ilBin res) else mkSizedLit oid w res
                            | otherwise -> expr'
              _ -> expr'

    specExpr = specExprWith valMap

    specExprWith env = go
      where
        specTy = specTypeWith env
        go (APrim oid ty PrimIf [c, thn, els]) =
            let c' = go c
            in  case resolveConst c' of
                  rc | isTrue rc -> go thn | isFalse rc -> go els
                     | otherwise -> foldSpecPrim oid (specTy ty) PrimIf [c', go thn, go els]
        go (APrim oid ty op args) = foldSpecPrim oid (specTy ty) op (map go args)
        go (AFunCall ty oid fname isC args) =
            let (ty', args') = (specTy ty, map go args)
            in  case (ty', fname == clog2FunName, map resolveConst args') of
                  (ATBit (SizeConst w), True, [ASInt _ (ATBit (SizeConst w1)) l1])
                    | let u = maskToWidth w1 (ilValue l1)
                    , u > 0 -> mkSizedLit oid w (log2 u)
                  _ -> AFunCall ty' oid fname isC args'
        go (ASParam ty oid) =
            let ty' = specTy ty
            in  case M.lookup oid env of
                  Just val -> case ty' of
                                ATBit (SizeConst w) -> mkSizedLit defaultAId w val
                                _                   -> ASInt defaultAId ty' (ilDec val)
                  Nothing  -> ASParam ty' oid
        go (ASInt oid ty lit) =
            let ty' = specTy ty
            in  case ty' of
                  ATBit (SizeConst w) | not (isCanonicalBitLit w (ilValue lit)) ->
                      ASInt oid ty' (ilSizedHex w (maskToWidth w (ilValue lit)))
                  _ -> ASInt oid ty' lit
        go (ASAny ty mval) =
            let ty' = specTy ty
            in  case (ty', fmap go mval) of
                  (ATBit (SizeConst w), Nothing) -> case fixedUnspec of
                    Just "A" -> ASInt defaultAId ty' (ilSizedHex w (aaaa w))
                    Just "0" -> ASInt defaultAId ty' (ilSizedHex w 0)
                    Just "1" -> ASInt defaultAId ty' (ilSizedHex w ((2 ^ w) - 1))
                    _        -> ASAny ty' Nothing
                  (_, mval') -> ASAny ty' mval'
        go gf@(AGenFor {}) =
            -- unrollGenForWith gives the value of the loop the id that it is
            -- passed.  Take that definition: the last one in sort order is a
            -- different one when the steps do not depend on each other.
            let ds = unrollGenForWith env defaultAId gf
                step dm (ADef i _ rhs _) =
                    M.insert i (specExprWith env (aSubst dm rhs)) dm
                dm_final = L.foldl' step M.empty (tsortADefs ds)
            in  case M.lookup defaultAId dm_final of
                  Just e  -> e
                  Nothing -> internalError
                                 "SimExpand.specExprWith: generate loop without an output definition"
        go e = (mapAExprChildren go e) { ae_type = specTy (ae_type e) }

    specClock (AClock osc gate) = AClock (specExpr osc) (specExpr gate)
    specReset (AReset w)        = AReset (specExpr w)
    specInout (AInout w)        = AInout (specExpr w)
    specAbsInput (AAI_Inout i sz) = AAI_Inout i (substASizeByName nameEnv sz)
    specAbsInput ai               = mapATypes specType ai
    all_spec_dmap = M.fromList [ (i, e) | ADef i _ e _ <- spec_defs ]
    resolveInstConst = go S.empty
      where
        go vis e@(ASDef _ i) | S.notMember i vis = case M.lookup i all_spec_dmap of
          Just rhs@(ASInt {}) -> rhs
          Just rhs@(ASDef {}) -> go (S.insert i vis) rhs
          _                   -> e
        go _ e = e

    specInst avi = (mapATypes specType avi)
        { avi_port_types = M.map specIType (avi_port_types avi)
        , avi_iargs      = map (resolveInstConst . specExpr) (avi_iargs avi) }
    specIFace ifc@(AIClock {}) = ifc { aif_clock = specClock (aif_clock ifc) }
    specIFace ifc@(AIReset {}) = ifc { aif_reset = specReset (aif_reset ifc) }
    specIFace ifc@(AIInout {}) = ifc { aif_inout = specInout (aif_inout ifc) }
    specIFace ifc = mapATypes specType (mapAExprs specExpr ifc)
    specProofObl (ProveEq e1 e2, mf)    = (ProveEq (specExpr e1) (specExpr e2), mf)
    specProofObl (ProveNotEq e1 e2, mf) = (ProveNotEq (specExpr e1) (specExpr e2), mf)

    -- An action whose condition is constant false never runs.  Its other
    -- arguments become zeros, so that an expression that is valid only at
    -- the sizes where the action runs is neither kept nor checked.
    deadArgs act = case aact_args act of
        (c : rest) | isFalse (resolveConst c) -> act { aact_args = c : map zeroArg rest }
        _ -> act
    zeroArg e = case aType e of
        ATBit (SizeConst w) -> mkSizedLit defaultAId w 0
        _ -> e

    apkg' = mapAActions deadArgs apkg0
    apkg0 = apkg { apkg_name                = mkId (getPosition (apkg_name apkg)) (mkFString spec_name)
                 , apkg_size_params         = []
                 , apkg_inputs              = map specAbsInput (apkg_inputs apkg)
                 , apkg_clock_domains       = mapSnd (map specClock) (apkg_clock_domains apkg)
                 , apkg_external_wire_types = M.map specIType (apkg_external_wire_types apkg)
                 , apkg_reset_list          = mapSnd specReset (apkg_reset_list apkg)
                 , apkg_state_instances     = map specInst (apkg_state_instances apkg)
                 , apkg_local_defs          = spec_defs
                 , apkg_rules               = map (mapATypes specType . mapAExprs specExpr) (apkg_rules apkg)
                 , apkg_interface           = map specIFace (apkg_interface apkg)
                 , apkg_proof_obligations   = map specProofObl (apkg_proof_obligations apkg) }

-- ===============

findGates :: [AAbstractInput] -> [AIFace] -> [ADef]  -> [AExpr]
findGates is fs ds =
    let
        in_gate_map = S.fromList [ g | (AAI_Clock _ (Just g)) <- is ]

        findGate e@(AMGate {}) gs                             = (e:gs)
        findGate e@(ASPort t i) gs | (S.member i in_gate_map) = (e:gs)
        findGate e gs                                         = gs

        def_gate_uses = findAExprs (exprFold findGate []) ds
        ifc_gate_uses = findAExprs (exprFold findGate []) fs
    in
        -- combine and remove duplicates
        S.toList $ S.union (S.fromList def_gate_uses) (S.fromList ifc_gate_uses)

-- ===============
