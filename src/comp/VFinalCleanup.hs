module VFinalCleanup (finalCleanup) where

import Data.List(nub)
import qualified Data.Map as M
import qualified Data.Set as S
import Position(noPosition)
import Flags(Flags, keepFires, removeUnusedMods, finalcleanup, keepInlined)
import Id
import FStringCompat(mkFString)
import VModInfo(vArgs, VArgInfo(..), VName(..), VeriPortProp(..))
import ASyntax
import ASyntaxUtil
import BackendNamingConventions(createVerilogNameMapForAVInst)

--import Debug.Trace
-- import Util(traces)


-- ==============================

-- Build a state  containing:
--   * the names of the visited instances (for quick lookup)
--   * a map from local signal names to their definitions
--   * the instances in the module
--   * the instances that have been reached (and are thus connected)

-- Note: We make the assumption that all ports of a state element or
-- sub module are connected.  If we enter a submodule port, we add
-- all the submodule's ports to the connected list.

data ConnState = ConnState {
                     visited_wires :: S.Set AId,  -- marking for visited nodes
                     visited_insts :: S.Set AId,
                     defs          :: M.Map AId ADef,
                     instances     :: M.Map AId AVInst,  -- instances from the package
                     -- for a signal, the instance ports that it is
                     -- connected to as an inout argument
                     inout_conns   :: M.Map AId [AId],
                     flags         :: Flags
                 }

-- ==============================

-- Final cleanup of the ASyntax before Verilog generation.
--  * removes unused state module if flag is set
--  * removes unused variables introduced during veri quirks
finalCleanup :: Flags -> ASPackage -> ASPackage
finalCleanup flags pin = (unusedm) pin
    where
      unusedm = if (cleanup) then removeUnusedInsts flags else id
      -- only do this phase if the LSB of the flag is 1
      -- (this flag may be extended to have other functions for other bits)
      cleanup = odd $ finalcleanup flags


-- Returns the package with only the wires and instances which are
-- connected to an output.  (Optionally keeps all the instances, and
-- their port connection, if the removeUnusedMods flag is off.)
--   Note: This assumes that all foreign function calls are connected.
--   Typically synthesizable modules will not have any foreign functions.
--   Note: Removed instances also need to have their ports removed from
--   the state output list in the ASPackage.  XXX hack used to do this
removeUnusedInsts :: Flags -> ASPackage -> ASPackage
removeUnusedInsts flags package =
    package { aspkg_state_instances = ss'',
              aspkg_state_outputs = sos',
              aspkg_values = ds' }
    where
          keepInlinedMods = keepInlined flags
          ds = aspkg_values package
          ss = aspkg_state_instances package
          sos = aspkg_state_outputs package

          os = aspkg_outputs package
          ios = aspkg_inouts package
          fs = aspkg_foreign_calls package

          (cdefs,cinsts) = -- traces("conn outputs is: " ++ ppReadable markedConn) $
                           -- traces("conn package: " ++ ppReadable package ) $
                           connectedNode flags markedConn ss ds
          ds' = filter isDefUsed ds
          isDefUsed :: ADef -> Bool
          isDefUsed def@(ADef i _ _ _) = S.member (adef_objid def) cdefs
          ss'' = if (removeUnusedMods flags)
                 then filter isModuleUsed ss
                 else ss
          isModuleUsed :: AVInst -> Bool
          isModuleUsed inst = S.member (avi_vname inst) cinsts
          sos' = if (removeUnusedMods flags)
                 then filter isPortOfConnectedInst sos
                 else sos
          isPortOfConnectedInst (i,_) =
              -- XXX This uses a hack (getRootName) to get the instance name
              (getRootName i) `S.member` (S.map (getIdString) cinsts)

          -- started with the outputs, the inouts (and the signals that
          -- the interface inouts are connected to), any kept firing
          -- signals, any kept instances, and the wires used in foreign
          -- function calls
          avdefs = concat [afc_writes fc | (_,fcs) <- fs, fc <- fcs]
          markedConn :: [AId]
          markedConn = (map fst os) ++ (map fst ios) ++
                       aVars (aspkg_inout_values package) ++
                       fires ++ instconn ++
                       aVars fs ++ avdefs ++
                       inlinedports ++ keepEvenUnused
          instconn   = if (removeUnusedMods flags)
                       then []
                       else concatMap (getPortIdsFromInst flags) ss
          fires = if (keepFires flags)
                  then [i | def@(ADef i t e _) <- ds, isFire i ]
                  else []
          inlinedports = if (keepInlinedMods)
                         then aspkg_inlined_ports package
                         else []
          keepEvenUnused = [i | def@(ADef i _ _ _) <- ds, hasIdProp i IdP_keepEvenUnused]

-- return a  set of connected nodes and connected instances
connectedNode :: Flags -> [AId] -> [AVInst] ->  [ADef]  -> (S.Set AId, S.Set AId)
connectedNode flags outputs ainsts din = (visited_wires cstate, visited_insts cstate)
    where
    defMap  = M.fromList (map (\d@(ADef i _ _ _) -> (i,d))  din)
    instMap = M.fromList (map (\inst -> (avi_vname inst,inst)) ainsts)
    inoutMap = M.fromListWith (++)
                   [ (i, [p]) | inst <- ainsts,
                                (i, p) <- getInoutArgConns inst ]
    initState = (ConnState S.empty S.empty defMap instMap inoutMap flags)
    cstate = connected initState outputs

-- traverse the design.
connected :: ConnState -> [AId] -> ConnState
connected cstate [] = cstate
connected cstate (h:rest) |  S.member h (visited_wires cstate) = connected cstate rest
connected cstate (h:rest) = connected cstate'  (newvars ++ inoutconns ++ rest )
    where
        (cstate', newvars) = case (M.lookup h (defs cstate)) of
                               Nothing    -> handleInst cstate h
                               Just def   -> handleExpr cstate h (adef_expr def)
        -- an inout is bidirectional, so the instances which have this
        -- signal as an inout argument are connected, too
        inoutconns = M.findWithDefault [] h (inout_conns cstate)

-- pull out var from def
handleExpr :: ConnState -> Id -> AExpr -> (ConnState,[Id])
handleExpr cstate thisId thisExpr = (cstate',newvars)
    where
      cstate' = cstate { visited_wires = S.insert thisId (visited_wires cstate)}
      newvars = aVars thisExpr

handleInst :: ConnState -> Id -> (ConnState,[Id])
handleInst cstate instId = handleInst2 rootId
    where
      rootName = getRootName instId
      rootId   = mkId noPosition (mkFString rootName)
      --
      handleInst2 :: Id -> (ConnState,[Id])
      handleInst2 rid | rid `S.member` (visited_insts cstate) =
          -- mark the signal as visited, so that it is only handled once
          (cstate { visited_wires = S.insert instId (visited_wires cstate) }, [])
      handleInst2 rid = (cstate',newvars)
          where
            cstate' = cstate { visited_insts = S.insert rid (visited_insts cstate),
                               visited_wires = S.insert instId (visited_wires cstate)}
            newvars = case (M.lookup rid (instances cstate)) of
                         Just i  -> getPortIdsFromInst (flags cstate) i
                         Nothing -> [] -- inputs have no defs

-- Get AIds from an instance, ports plus clock and reset
getPortIdsFromInst :: Flags -> AVInst -> [AId]
getPortIdsFromInst flags inst =
        cr ++ portids ++ inoutids
    where
        cr = aVars inst
        (_,ports) = unzip $ createVerilogNameMapForAVInst flags inst
        portids = map (\s -> mkId noPosition s) (nub (ports))
        -- the inouts in the interface of the instance
        inoutids = [ i | (_, (i, _, _)) <- getIfcInoutPorts inst ]

-- For each inout argument of an instance, returns the signal which is
-- connected to it, paired with an Id for the port of the instance
getInoutArgConns :: AVInst -> [(AId, AId)]
getInoutArgConns inst =
    [ (i, port_id) |
          (Port (VName port_str, pps) _ _, e)
              <- zip (vArgs (avi_vmi inst)) (avi_iargs inst),
          VPinout `elem` pps,
          let port_str' = getIdString (avi_vname inst) ++ "$" ++ port_str,
          let port_id = mkId noPosition (mkFString port_str'),
          i <- aVars e ]

-- XXX This is hack to get the instance name; need a better data model
getRootName :: Id -> String
getRootName id = takeWhile ((/=) '$') (getIdString id)
