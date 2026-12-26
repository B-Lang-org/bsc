module AConv (aConv, aTypeConv, isLocalAId) where

import Util(itos, headOrErr, initOrErr, lastOrErr, log2, concatMapM, makePairs)
import qualified Data.Map as M
import qualified Data.Set as S
import Control.Monad(when, liftM, forM, zipWithM)
import Data.Bits(shiftL)
import Classic(isClassic)
import Control.Monad.Except(throwError)
import Control.Monad.State(StateT, runStateT, gets, get, put, modify)
import Control.Monad.Reader(ReaderT, runReaderT, withReaderT, ask)
import PPrint(ppReadable, ppString)
import PFPrint(pfpString)
import Position
import Id
import FStringCompat
import Flags(Flags)
import PreStrings(sSigned)
import PreIds(idBit, idActionValue_, idAVAction_, idAVValue_, idClockOsc, idClockGate,
              idInout_, idPrimArray, idPrimPair, idPrimFst, idPrimSnd, idPrimUnit,
              idTAdd, idTSub, idTMul, idTDiv, idTLog, idTExp, idTMax, idTMin)
import Pragma
import Error(internalError, EMsg, WMsg, ErrMsg(..),
             ErrorHandle, bsError, bsWarning)
import ISyntax hiding (aVars)
import ISyntaxUtil
import IExpandUtils(isNumericIType)
import ITransform(iTransExpr, iTransBoolExpr)
import IntLit(IntLit(..), ilDec, ilSizedDec, ilSizedHex, ilBin)
import ASyntax
import ASyntaxUtil
import GenWrapUtils(isGenId, dropGenSuffixId)
import Prim
import Data.List(genericLength, nub)
import Data.Maybe(fromMaybe)
import VModInfo(lookupOutputClockWires, lookupOutputResetWire,
                lookupIfcInoutWire, vArgs, VArgInfo(..))
import SignalNaming
import InstNodes(mkInstTree)

-- import Wires

-- Used by commented-out makeIdMap
--import Data.Char(isDigit)
--import Util(sortGroup)
--import PreStrings(fsUnderscore)

--import Debug.Trace


-- =====
-- Naming conventions

-- XXXX  This will need overhauling

aconvPref :: String
aconvPref = "__d"

-- This is used by AExpand
isLocalAId :: Id -> Bool
isLocalAId i = isBadId i || isFromRHSId i

-- =====

-----
-- Conversion monad.

type CSEMap = M.Map AExpr (AId, AType, AExpr)

type IEDefMap = M.Map Id (AExpr, [DefProp])
data GenScope = GenScope {
        gsBound :: S.Set AId, -- gvId, optional accId, plus local def IDs in this scope
        gsDefs  :: [ADef],    -- accumulated local defs (reverse creation order)
        gsCse   :: CSEMap,    -- CSE map for regular defs in this scope
        gsLpCse :: CSEMap     -- CSE map for DefP_LocalParam defs in this scope
        }

data AState = AState {
        errHandle :: ErrorHandle,
        varNo :: !Int, -- for new variable names
        cseMap :: CSEMap, -- for CSE
        lpCseMap :: CSEMap, -- for DefP_LocalParam CSE (param / $clog2 helpers)
        lpDefList :: [ADef], -- accumulated DefP_LocalParam defs (reverse order)
        acGenScopes :: [GenScope], -- active generate-for scopes (innermost first)
        stVarMap :: IdMap, -- I-expr names to A-expr names
        ieDefMap :: IEDefMap, -- accumulated definitions
        flags :: Flags, -- to hold the flags on the Monad
        wmsgs :: [WMsg] -- to hold accumulated warnings
        }

type IdMap = M.Map Id Id

type M = ReaderT Bool (StateT AState (Either EMsg))

aInitState :: ErrorHandle -> IdMap -> Flags -> AState
aInitState errh svm flags =
    AState {
             errHandle = errh,
             varNo = 1,
             cseMap = M.empty,
             lpCseMap = M.empty,
             lpDefList = [],
             acGenScopes = [],
             stVarMap = svm,
             ieDefMap = M.empty,
             flags = flags,
             wmsgs = []
           }

getMap :: M (M.Map AExpr (AId, AType, AExpr))
getMap = liftM cseMap (get)

-- generate an identifier from an expression and add a unique suffix:
-- e.g., x_PLUS_5__d323
newAIdFromAExpr :: Position -> AExpr -> M AId
newAIdFromAExpr p expr = do
        s <- get
        let n = varNo s
            new_name = signalNameFromAExpr expr ++ "_" ++ aconvPref ++ itos n
            new_id = setFromRHSId $ mkId p (mkFString new_name)
            new_id' = if (isSignCast expr)
                      then setSignedId new_id
                      else new_id
        put (s { varNo = n+1 })
        return new_id'
  where isSignCast (AFunCall { ae_funname = name }) = name == sSigned
        isSignCast _ = False

addMap :: AExpr -> AId -> AType -> M ()
addMap e i t = do
        s <- get
        put (s { cseMap = M.insert (canonGenForKey e) (i, t, e) (cseMap s) })

-- Find the index of the innermost active GenScope whose bound variables
-- intersect `vs` (Nothing if `vs` is completely free of all active scopes).
findTargetGenScope :: S.Set AId -> [GenScope] -> Maybe Int
findTargetGenScope vs = go 0
  where
    go _ [] = Nothing
    go k (gs:rest)
      | not (S.disjoint vs (gsBound gs)) = Just k
      | otherwise                        = go (k + 1) rest

findInGenScope :: Bool -> Int -> AExpr -> AType -> Position -> M (AId, AType, AExpr)
findInGenScope isLp idx e t pos = do
    scopes <- gets acGenScopes
    let gs  = scopes !! idx
        mp  = if isLp then gsLpCse gs else gsCse gs
        key = if isLp then e else canonGenForKey e
    case M.lookup key mp of
      Just ite -> return ite
      Nothing -> do
        i <- newAIdFromAExpr pos e
        let props = [DefP_LocalParam | isLp]
            d     = ADef i t e props
            updGs g = g { gsBound = S.insert i (gsBound g)
                        , gsDefs  = d : gsDefs g
                        , gsCse   = if isLp then gsCse g else M.insert key (i, t, e) (gsCse g)
                        , gsLpCse = if isLp then M.insert key (i, t, e) (gsLpCse g) else gsLpCse g }
            updAt 0 (x:xs) = updGs x : xs
            updAt k (x:xs) = x : updAt (k - 1) xs
            updAt _ []     = []
        modify $ \s -> s { acGenScopes = updAt idx (acGenScopes s) }
        return (i, t, e)

withGenScope :: [AId] -> M a -> M (a, [ADef])
withGenScope boundIds act = do
    let gs0 = GenScope { gsBound = S.fromList boundIds, gsDefs = [], gsCse = M.empty, gsLpCse = M.empty }
    modify $ \s -> s { acGenScopes = gs0 : acGenScopes s }
    res <- act
    s1 <- get
    case acGenScopes s1 of
      (gs:rest) -> do
          put (s1 { acGenScopes = rest })
          return (res, reverse (gsDefs gs))
      [] -> internalError "AConv.withGenScope: empty scope stack"

checkGenNoDepArgs :: Position -> String -> [AExpr] -> M ()
checkGenNoDepArgs pos what args = do
    scopes <- gets acGenScopes
    let bound = S.unions (map gsBound scopes)
    when (not (S.null bound) && any (\a -> not (S.disjoint bound (S.fromList (aVars a)))) args) $ do
        let attrWord = if isClassic () then "the `{-# verilog #-}' pragma" else "the synthesize attribute"
        throwError (pos, ESizePolyUnsupported what []
            ("Only pure expressions and loop-independent or zero-argument submodule reads are allowed inside a symbolic-length Vector, or remove " ++
             attrWord ++ " so the module is specialized per call site."))

findLocalParam :: AExpr -> AType -> Position -> M (AId, AType, AExpr)
findLocalParam e t pos = do
        scopes <- gets acGenScopes
        let vs = S.fromList (aVars e)
        case findTargetGenScope vs scopes of
          Just idx -> findInGenScope True idx e t pos
          Nothing -> do
            s0 <- get
            case M.lookup e (lpCseMap s0) of
              Just ite -> return ite
              Nothing -> do
                i <- newAIdFromAExpr pos e
                let d = ADef i t e [DefP_LocalParam]
                modify $ \s -> s { lpCseMap = M.insert e (i, t, e) (lpCseMap s)
                                 , lpDefList = d : lpDefList s }
                return (i, t, e)

transId :: Id -> M Id
transId i = do s <- get
               return (trId (stVarMap s) i)

getDA :: M IEDefMap
getDA = liftM ieDefMap (get)

addDA :: Id -> AExpr -> [DefProp] -> M ()
addDA i e p = do s <- get
                 -- traceM $ "addDa adding " ++ ppReadable (i,p)
                 put (s { ieDefMap = M.insert i (e,p) (ieDefMap s) })

addWarning :: WMsg -> M ()
addWarning w = do s <- get
                  put (s {wmsgs = w:(wmsgs s)})


getFlags :: M Flags
getFlags = liftM flags (get)

{-
getWMsgs :: M [WMsg]
getWMsgs = M $ \ s -> (s, wmsgs s)
-}

-----

aConv :: ErrorHandle -> [PProp] -> Flags -> IModule a -> IO APackage
aConv errh pps flags imod =
    let itr = makeIdMap (map fst (imod_state_insts imod))
        state = aInitState errh itr flags
    in  case runStateT (runReaderT (aDo imod) False) state of
          Left emsg -> bsError errh [emsg]
          Right (apkg, s) ->
              do
                  let wmessages = wmsgs s
                  when ((not . null) wmessages) $ bsWarning errh wmessages
                  return apkg


-- This checks for methods which are calling tasks or foreign functions.
-- Such calls cannot be guaranteed to output in TRS order, and thus a
-- warning is issued.  This returns a list of offending methods and the
-- positions of task/function calls inside them.
checkForeign :: AIFace -> M [(AId, [Position])]
checkForeign (AIDef { }) = return []
checkForeign (AIClock { }) = return []
checkForeign (AIReset { }) = return []
checkForeign (AIInout { }) = return []
checkForeign a@(AIAction { }) =
    checkForeignInRules (aif_name a) (aif_body a)
checkForeign a@(AIActionValue { }) =
    checkForeignInRules (aif_name a) (aif_body a)

checkForeignInRules :: AId -> [ARule] -> M [(AId, [Position])]
checkForeignInRules method rs =
    let foreign_poss =
            [getPosition i | (ARule { arule_actions = as }) <- rs,
                             (AFCall { aact_objid = i }) <- as] ++
            -- task actions are foreign function calls too
            [getPosition i | (ARule { arule_actions = as }) <- rs,
                             (ATaskAction { aact_objid = i }) <- as]
        filtered_poss = nub $ filter isUsefulPosition foreign_poss
    in  if (not (null foreign_poss))
        then return [(method, filtered_poss)]
        else return []


aDo :: IModule a -> M APackage
aDo imod@(IModule mi fmod be wi ps iks its clks rsts itvs pts idefs rs ifc ffcalNo cmap) = do
        flags <- getFlags

        -- AVInst keeps the types of method ports
        let tsConv :: Id -> [IType] -> ([[AType]], Maybe AType, [AType])
            tsConv i ts =
                let inputs = initOrErr "tsConv" ts
                    res = lastOrErr "tsConv" ts
                    in_types = map (aTupleTypesConv i) inputs
                    (en_type, val_type)
                      | isitActionValue_ res
                          = (Just (ATBitC 1), aTupleTypesConv i (getAV_Type res))
                      | isActionType res
                          = (Just (ATBitC 1), [])
                      | otherwise
                          = (Nothing, aTupleTypesConv i res)
                in (in_types, en_type, val_type)

        let (IRules sps irule_list) = rs
        arule_list <- mapM aRule irule_list
        --trace ("aDo rules extracted") $ return ()

        let lookupInstPorts  i = fromMaybe (M.empty) (M.lookup i pts)
        aitvs <- mapM (\ (i0, IStateVar b ui _ v es t tss _ _ hnames) ->
                        do i <- transId i0
                           let portTypes = lookupInstPorts (Just i0)
                           es' <- zipWithM aExprArg (vArgs v) es
                           -- XXX Lennart put a comment here to say "add ifc args in the AVInst list"
                           -- XXX because I think AVerilog filters out fake entries in the AVInst list as ifc args:
                           -- XXX patch in args here
                           return (AVInst (addIdProp i IdPProbe)
                                          (aTypeConv i t)
                                          ui
                                          (map (tsConv i) tss)
                                          portTypes
                                          v
                                          es'
                                          []))
                      itvs

        aifc <- mapM (aIface flags) ifc

        -- Check whether there are any methods calling tasks or foreign funcs,
        -- which need to be warned about
        methodss_to_warn <- mapM checkForeign aifc
        let methods_to_warn = concat methodss_to_warn
            meth_info_digested =
                map (\(i,poss) -> (pfpString i, getPosition i, poss))
                    methods_to_warn
        when (not (null methods_to_warn)) $
            addWarning (getPosition mi, WFCall meth_info_digested)

        -- any defs that have the keepEvenUnused property should be forced
        -- to be kept by calling aEDef to add them to maps in the monad
        -- (the result of aEDef is not needed, just the side effects)
        sequence_ [aEDef i e props | IDef i _ e props <- idefs,
                                     hasIdProp i IdP_keepEvenUnused ]

        defMap <- getDA
        cseMap <- getMap
        lpDefs <- reverse <$> gets lpDefList
        -- traceM $ "defMap = " ++ ppReadable defMap
        -- traceM $ "cseMap = " ++ ppReadable cseMap

        -- Restore original names to CSEd definitions, when possible.
        -- But prevent non-CSE defs from becoming CSE'd into other expressions.
        -- Similar to what is being done in ITransform, in iTransFixupDefNames.
        --
        let -- because we use "aSubst" to perform the substitution,
            -- we are doing an Id-to-Expr subst (not Id-to-Id) so we need to
            -- know the type in order to create the ASDef expr
            cse_ids_map :: M.Map AId (AType, [(AId, [DefProp])])
            cse_ids_map =
                let combineFn (t1, ips1) (_, ips2) = (t1, ips1 ++ ips2)
                in  M.fromListWith  combineFn
                        [ (cse_name, (ty, [(def_name, props)]))
                          | (def_name, ((ASDef ty cse_name), props))
                                <- M.toList defMap ]

            rename_map :: M.Map AId (AType, AId)
            rename_map =
                let -- the CSE name was generated with "newAIdFromAExpr"
                    pickId cse_id (ty, def_ips) =
                        -- filter out the non-CSE defs
                        case (filter (not . defPropsHasNoCSE . snd) def_ips) of
                          -- if they're all non-CSE, keep the CSE name
                          [] -> (ty, cse_id)
                          -- otherwise, filter out the bad names
                          names -> case (filter (not . isBadId . fst) names) of
                                     -- if they're all bad, use the CSE name
                                     [] -> (ty, cse_id)
                                     -- otherwise, take the first def name
                                     ((def_id, _):_) -> (ty, def_id)
                in  M.mapWithKey pickId cse_ids_map

            rename_id name = case (M.lookup name rename_map) of
                               Just (_, new_name) -> new_name
                               Nothing -> name

            -- replace refs to CSE'd names with references to the new name
            subst_map :: M.Map AId AExpr
            subst_map =
                let mapFn (ty, new_name) = ASDef ty new_name
                in  M.map mapFn rename_map

        --traceM("rename_map = " ++ ppReadable (M.toList rename_map))
        --traceM("subst_map = " ++ ppReadable (M.toList subst_map))

        let local_defs :: [ADef]
            local_defs =
                let defs_from_cse =
                        -- XXX props are lost on CSE'd defs
                        [ ADef (rename_id i) t (aSubst subst_map e) []
                          | (_, (i, t, e)) <- M.toList cseMap ]
                    non_cse_defs =
                        [ ADef i (ae_type e) (aSubst subst_map e) props
                          | (i, (e, props)) <- M.toList defMap,
                            defPropsHasNoCSE props ]
                in  defs_from_cse ++ non_cse_defs ++ lpDefs

        reset_list <- mapM (\ir -> do ar <- aReset ir
                                      return (getResetId ir, ar))
                           rsts

        clock_domains <- mapM (\(d, ics) -> do acs <- mapM aClock ics
                                               return (d, acs))
                              clks

        return  (APackage { apkg_name = unQualId (dropGenSuffixId mi),
                            apkg_is_wrapped = fmod,
                            apkg_backend = be,
                            apkg_size_params = [ i | (i, k) <- iks ],
                            apkg_inputs = map aAbstractInput its,
                            apkg_external_wires = wi,
                            apkg_external_wire_types = lookupInstPorts Nothing,
                            apkg_clock_domains = clock_domains,
                            apkg_reset_list = reset_list,
                            apkg_state_instances = aSubst subst_map aitvs,
                            apkg_local_defs = local_defs,
                            apkg_rules = aSubst subst_map arule_list,
                            apkg_schedule_pragmas = sps,
                            apkg_interface = aSubst subst_map aifc,
                            apkg_inst_comments = cmap,
                            apkg_inst_tree = mkInstTree imod,
                            apkg_proof_obligations = [] })

aAbstractInput :: IAbstractInput -> AAbstractInput
aAbstractInput (IAI_Port (i,t)) = (AAI_Port (i, aTypeConv i t))
aAbstractInput (IAI_Clock osc mgate) = (AAI_Clock osc mgate)
aAbstractInput (IAI_Reset r) = (AAI_Reset r)
aAbstractInput (IAI_Inout r n) = (AAI_Inout r (ASize n))

aIface :: Flags -> IEFace a -> M AIFace
aIface flags iface@(IEFace i its maybe_e maybe_rs wp fi) = do
        --trace ("enter " ++ ppReadable i) $ return ()
        -- `its` is grouped by source-language argument (one inner list per
        -- argument); aif_inputs keeps that grouping, with one inner list of
        -- ports per argument (a singleton for an unsplit argument, several for
        -- a struct/tuple argument split into multiple ports by SplitPorts).
        let its' = [ [ (arg_i, aTypeConv arg_i arg_t)
                     | (arg_i, arg_t) <- group ]
                   | group <- its ]
            g = if isRdyId i then aSBool True else ASDef aTBool (mkRdyId i)
        case (maybe_e, maybe_rs) of
          (Nothing, Nothing) -> internalError ("AConv.aIface nothing in it "
                                              ++ ppReadable iface)
          (Just (e, t), Nothing)
            | t == itClock
            -> do
              ac <- case e of
                      ICon _ (ICClock { iClock = c }) -> aClock c
                      _ -> internalError ("AConv.aIface not clock " ++ ppReadable e)
              return $ AIClock i ac fi
            | t == itReset
            -> do
              ar <- case e of
                      ICon _ (ICReset { iReset = r }) -> aReset r
                      _ -> internalError ("AConv.aIFace not reset " ++ ppReadable e)
              return $ AIReset i ar fi
            | isitInout_ t
            -> do
              ar <- case e of
                      ICon _ (ICInout { iInout = r }) -> aInout r
                      _ -> internalError ("AConv.aIFace not inout " ++ ppReadable e)
              return $ AIInout i ar fi
            | t == itAction
              -> internalError ("AConv.aIFace actions should have become rules "
                                ++ ppReadable iface)
            | otherwise
            -> do
              ae <- aExpr e
              return (AIDef i its' wp g (ADef i (aTypeConv i t) ae []) fi [])

          (Nothing, Just rs) -> do
                                   arule_list <- mapM aRule (extractRules rs)
                                   --trace ("exit " ++ ppReadable i) $ return ()
                                   return $ AIAction its' wp g i arule_list fi


          (Just (val_, t), Just rs) -> do
                                   arule_list <- mapM aRule (extractRules rs)
                                   ae <- aExpr val_
                                   --trace ("exit av " ++ ppReadable i) $ return ()
                                   return (AIActionValue its' wp g i arule_list
                                           (ADef i (aTypeConv i t) ae []) fi )
                                   -- should internalError if size(val_)==0 XXX

aRule :: IRule a -> M ARule
aRule (IRule i rps s wp p a orig isl) = do
        --trace ("enter rule " ++ ppReadable i) $ return ()
        p' <- aSExpr p
        as' <- aAction i a
        -- traceM $ "exit rule " ++ ppReadable i
        return (ARule i rps s wp p' as' [] orig)

aReset :: IReset a -> M AReset
aReset r = do
  -- traceM (ppReadable r)
  r' <- case (getResetWire r) of
          IAps (ICon i (ICSel { iConType = itReset })) _ [(ICon vid (ICStateVar {iVar = sv}))] ->
            let i_rstn = lookupOutputResetWire i (getVModInfo sv)
            in  return (mkOutputWire vid i_rstn)
          ICon idNoReset (ICPrim itBit1 PrimResetUnassertedVal) -> do
            return (APrim idNoReset aTBool  PrimResetUnassertedVal [])
          wire_exp -> aSExpr wire_exp
  return (AReset r')

aInout :: IInout a -> M AInout
aInout r = do
  -- traceM (ppReadable r)
  r' <- case (getInoutWire r) of
          e@(IAps (ICon i (ICSel {})) _ [(ICon vid (ICStateVar {iVar = sv}))])
              -> let t = iGetType e
                     i_iot = lookupIfcInoutWire i (getVModInfo sv)
                 in  if (isitInout_ t)
                     then return (mkIfcInoutN (ASize (getInout_Size t)) vid i_iot)
                     else internalError ("aInout: sel not Inout_ type: " ++
                                         ppReadable e)
          e@(ICon _ (ICModPort t)) ->
              if (isitInout_ t)
              then aSExpr e
              else internalError ("aInout: modport not Inout_ type: " ++
                                  ppReadable e)
          e -> internalError ("aInout: unexpected IExpr: " ++ ppReadable e)
  return (AInout r')

aClock :: IClock a -> M AClock
aClock c = do
  case getClockWires c of
    IAps (ICon _ (ICTuple {fieldIds = [f_osc, f_gate]})) _ [e_osc, e_gate] |
      f_osc == idClockOsc && f_gate == idClockGate -> do
        a_osc  <- aSExpr e_osc
        a_gate <- aSExpr e_gate
        return (AClock { aclock_osc = a_osc, aclock_gate = a_gate })
    -- output clock fields
    IAps (ICon i (ICSel { iConType = itClock })) _ [(ICon vid (ICStateVar {iVar = sv}))] ->
        let (i_osc, mi_gate) = lookupOutputClockWires i (getVModInfo sv)
            osc_aexpr = mkOutputWire vid i_osc
            gate_aexpr = case (mi_gate) of
                             Nothing -> aTrue
                             Just i_gate -> -- mkOutputWire vid i_gate
                                            AMGate aTBool vid i
        in  return (AClock { aclock_osc = osc_aexpr,
                             aclock_gate = gate_aexpr })
    _ -> internalError ("AConv.ASClock: " ++ (show c))

-- Preserve every source method argument in its positional slot.
-- A zero-port argument (PrimUnit, e.g. void or an empty SplitPorts struct)
-- maps to an empty tuple ATuple (ATTuple []) [], which carries 0 hardware
-- ports while keeping subsequent argument positions aligned with VFieldInfo.
aMethodArgExpr :: IExpr a -> M AExpr
aMethodArgExpr e | iGetType e == itPrimUnit = return $ ATuple (ATTuple []) []
aMethodArgExpr e = aSExpr e

aZeroExpr :: Id -> AType -> AExpr
aZeroExpr i t@(ATTuple ts) = ATuple t (map (aZeroExpr i) ts)
aZeroExpr i t              = ASInt i t (ilDec 0)

aSExpr :: IExpr a -> M AExpr
aSExpr e = do
        e' <- aExpr e
        noCSE <- ask
        case e' of
         (ASInt _ _ _) -> return e'
         (ASDef _ _) -> return e'
         (ASPort _ _) -> return e'
         (ASParam _ _) -> return e'
         (ASStr _ _ _) -> return e'
         (ASAny _ _) -> return e'
         (ASClock _ _) -> return e'
         (ASReset _ _) -> return e'
         (ASInout _ _) -> return e'
         _ | noCSE -> return e'
         _ -> do
                (i, t, e'') <- find e' (aType e') (getIExprPosition e)
                return (ASDef t i)

aExprArg :: VArgInfo -> IExpr a -> M AExpr
aExprArg (SizeParam _) (ICon _ (ICSize { iSizeVal = sz })) =
    return (sizeToAExpr (ASize sz))
aExprArg (SizeParam _) (ICon _ (ICInt { iVal = IntLit { ilValue = n } })) =
    return (sizeToAExpr (SizeConst n))
aExprArg (SizeParam _) e = aExprNoCSE e
aExprArg (Param _) (ICon _ (ICSize { iSizeVal = sz })) =
    return (sizeToAExpr (ASize sz))
aExprArg (Param _) e = aExprNoCSE e
aExprArg _         e = aExpr e

aExprNoCSE :: IExpr a -> M AExpr
aExprNoCSE e = withReaderT (const True) (aExpr e)

iExprToBoundSize :: IExpr a -> Maybe ASize
iExprToBoundSize (ICon _ (ICInt { iVal = IntLit { ilValue = n } }))
    | n >= 0 = Just (SizeConst n)
    | otherwise = Nothing
iExprToBoundSize (ICon _ (ICSize { iConType = ITAp _ (ITNum 32), iSizeVal = sz })) = Just (ASize sz)
iExprToBoundSize (ICon _ (ICValue { iValDef = e })) = iExprToBoundSize e
iExprToBoundSize (IAps (ICon _ (ICPrim _ op)) [ITNum 32] [e])
    | op `elem` [PrimIntegerToBit, PrimIntegerToUIntBits, PrimIntegerToIntBits] = symIntToBoundSize e
iExprToBoundSize _ = Nothing

symIntToBoundSize :: IExpr a -> Maybe ASize
symIntToBoundSize (ICon _ (ICInt { iVal = IntLit { ilValue = n } }))
    | n >= 0 = Just (SizeConst n)
    | otherwise = Nothing
symIntToBoundSize (ICon _ (ICSize { iSizeVal = sz })) = Just (ASize sz)
symIntToBoundSize (ICon _ (ICValue { iValDef = e })) = symIntToBoundSize e
symIntToBoundSize (IAps (ICon _ (ICPrim _ PrimIntegerAdd)) _ [a, b]) =
    aSizeAdd <$> symIntToBoundSize a <*> symIntToBoundSize b
symIntToBoundSize (IAps (ICon _ (ICPrim _ PrimIntegerSub)) _ [a, b]) =
    aSizeSub <$> symIntToBoundSize a <*> symIntToBoundSize b
symIntToBoundSize (IAps (ICon _ (ICPrim _ PrimIntegerMul)) _ [a, b]) =
    aSizeMul <$> symIntToBoundSize a <*> symIntToBoundSize b
symIntToBoundSize _ = Nothing

aExpr :: IExpr a -> M AExpr
aExpr exp@(IAps (ICon isel (ICPrim _ PrimSelect)) [ITNum i1, ITNum i2, ITNum i3] [e]) = do
        e' <- aSExpr e
        if i2 < i3 && i3-i2 >= i1
           then
            return $ APrim isel (ATBitC i1) PrimExtract [e', aNat (i1+i2-1), aNat i2]
           else
            internalError ("aExpr select: bad bit selection\n" ++
                           ppReadable (getIdPosition isel) ++ ppReadable exp)
aExpr (IAps (ICon isel (ICPrim _ PrimSelect)) [t1, t2, _] [e])
    | isNumericIType t1 && isNumericIType t2 = do
        e' <- aSExpr e
        let k  = ASize t1
            lo = ASize t2
            hi = aSizeSub (aSizeAdd k lo) (SizeConst 1)
        return $ APrim isel (ATBit k) PrimExtract [e', sizeToAExpr hi, sizeToAExpr lo]

aExpr (IAps (ICon i (ICPrim _ PrimExtract)) [t1, _, t2] [e, h, l])
    | Just hi <- iExprToBoundSize h
    , Just lo <- iExprToBoundSize l
    , case (t1, t2) of { (ITNum _, ITNum _) -> False; _ -> True }
    , isNumericIType t1 && isNumericIType t2 = do
        e' <- aSExpr e
        let sz2 = ASize t2
            r   = aSizeAdd (aSizeSub hi lo) (SizeConst 1)
            slice = APrim i (ATBit r) PrimExtract [e', sizeToAExpr hi, sizeToAExpr lo]
        if eqASize r sz2
          then return slice
          else do s' <- mkSimpleAExpr (getIdPosition i) slice
                  return (APrim i (ATBit sz2) PrimZeroExt [s'])
aExpr (IAps (ICon i (ICPrim _ PrimExtract)) [ITNum i1, _, ITNum i2] [e,h,l]) = do
        let n = log2 i1
        errh <- gets errHandle
        es' <- mapM aSExpr [e, eTrunc errh n h, eTrunc errh n l]
        return $ APrim i (ATBitC i2) PrimExtract es'
aExpr (IAps (ICon i (ICPrim _ PrimExtract)) [t1, _, t2] [e, h, l])
    | isNumericIType t1 && isNumericIType t2 = do
        es' <- mapM aSExpr [e, h, l]
        return $ APrim i (ATBit (ASize t2)) PrimExtract es'
-- XXX we can remove PrimRange here, or keep it
aExpr (IAps (ICon i (ICPrim _ PrimRange)) _ [_,_,e]) =
        aSExpr e
-- XXX hack to get strings into the compiler (masquerade as integers or bits)
aExpr (IAps (ICon i1 (ICPrim _ PrimIntegerToBit)) _ [IAps (ICon i2 (ICPrim _ PrimStringToInteger)) _ [s]]) =
        aExpr s
-- Lower symbolic Integer -> Bit/UInt/Int conversions directly via 64-bit signed/unsigned AExprs.
aExpr (IAps (ICon i (ICPrim _ op)) [t] [e])
    | op `elem` [PrimIntegerToBit, PrimIntegerToUIntBits, PrimIntegerToIntBits]
    , isNumericIType t = do
        let pos = getIdPosition i
        (nn, e64) <- aSymInt64 i pos e
        resizeAExpr i pos (not nn) 64 (ASize t) e64
-- Lower parameterized generate-for pack (PrimGenPack) to an AGenFor ADef.
aExpr (IAps (ICon ci (ICPrim _ PrimGenPack)) [len_t, sa_t, vsz_t]
            [ICon gvId (ICSize _ _), bodyE])
    | isNumericIType len_t && isNumericIType sa_t && isNumericIType vsz_t = do
        let pos    = getIdPosition ci
            lenSz  = ASize (normNumIType len_t)
            elemSz = ASize (normNumIType sa_t)
            totSz  = ASize (normNumIType vsz_t)
            outTy  = ATBit totSz
        (body', lds) <- withGenScope [gvId] (withReaderT (const False) (aExpr bodyE))
        let genE = AGenFor outTy gvId lenSz (AGKPack elemSz) body' lds
        (outId, _, _) <- find genE outTy pos
        return (ASDef outTy outId)
-- Lower parameterized generate-for fold/scan (PrimGenFold) to an AGenFor ADef.
aExpr (IAps (ICon ci (ICPrim _ PrimGenFold)) [len_t, acc_t, out_t]
            [ICon _ (ICInt { iVal = IntLit _ _ flCode }), ICon gvId (ICSize _ _),
             ICon accId (ICModParam _), stepE, initOrBaseE])
    | isNumericIType len_t && isNumericIType acc_t && isNumericIType out_t = do
        let pos     = getIdPosition ci
            lenSz   = ASize (normNumIType len_t)
            accSz   = ASize (normNumIType acc_t)
            outSz   = ASize (normNumIType out_t)
            outTy   = ATBit outSz
            hasInit = (flCode `mod` 2) == 1
            isRight = ((flCode `div` 2) `mod` 2) == 1
            isScan  = ((flCode `div` 4) `mod` 2) == 1
        initOrBase' <- aSExpr initOrBaseE
        (step', lds) <- withGenScope [gvId, accId] (withReaderT (const False) (aExpr stepE))
        let kind = AGKFold { agk_acc_var  = accId
                           , agk_acc_w    = accSz
                           , agk_is_right = isRight
                           , agk_is_scan  = isScan
                           , agk_init     = if hasInit then Just initOrBase' else Nothing
                           , agk_base     = if hasInit then Nothing else Just initOrBase' }
            genE = AGenFor outTy gvId lenSz kind step' lds
        (outId, _, _) <- find genE outTy pos
        return (ASDef outTy outId)
-- Lower undecided symbolic Integer comparisons (==, <=, <) to hardware 64-bit comparisons.
-- Inside a generate-for scope, keep pure constant/genvar operands inline so
-- AVerilog can split genvar-only guards into Verilog-2001 `generate if`.
aExpr (IAps (ICon i (ICPrim _ op)) _ [e1, e2])
    | op `elem` [PrimIntegerEQ, PrimIntegerLE, PrimIntegerLT] = do
        let pos = getIdPosition i
        inGen <- not . null <$> gets acGenScopes
        let runSide e = if inGen then withReaderT (const True) (aSymInt64 i pos e)
                        else do (nn, ea0) <- aSymInt64 i pos e
                                ea <- mkSimpleAExpr pos ea0
                                return (nn, ea)
        (nn1, ea) <- runSide e1
        (nn2, eb) <- runSide e2
        let needSigned = not (nn1 && nn2)
            aop = case (op, needSigned) of
                    (PrimIntegerEQ, _)     -> PrimEQ
                    (PrimIntegerLT, True)  -> PrimSLT
                    (PrimIntegerLT, False) -> PrimULT
                    (PrimIntegerLE, True)  -> PrimSLE
                    (PrimIntegerLE, False) -> PrimULE
                    _                      -> internalError ("AConv.aExpr: unexpected Integer cmp: " ++ show op)
        return (APrim i aTBool aop [ea, eb])
-- special cases for sign and zero extensions, since they depend on the type information
aExpr e@(IAps (ICon i (ICPrim _ PrimSignExt)) [_,_,t] es)
    | isNumericIType t = do
        es' <- mapM aSExpr es
        return $ APrim i (ATBit (ASize t)) PrimSignExt es'
aExpr e@(IAps (ICon i (ICPrim _ p)) ts es) | realPrim p = do
        es' <- mapM aSExpr (if p `elem` assocPrims then concatMap (joinOp p) es else es)
        --traceM (ppReadable (es, es'))
        return $ APrim i (primType p ts es') p es'

-- error if "avValue_" is applied to too many arguments
-- (so that the following other case arms can assume this check)
aExpr (IAps (ICon i (ICSel { })) ts (e:es))
    | (i == idAVValue_) && (not (null es))
    = internalError ("aExpr: too many arguments to avValue_: " ++
                     ppReadable es)

aExpr e@(IAps (ICon _ (ICSel {})) _ _) = aSelExpr sels selExpr
    where
      (sels, selExpr) = unfoldICSel e

      unfoldICSel :: IExpr a -> ([(Id, AType)], [IExpr a])
      unfoldICSel e@(IAps (ICon i (ICSel {})) _ [e']) =
          let (sels, a) = unfoldICSel e'
          in  ((i, aTypeConvE e $ iGetType e) : sels, a)
      unfoldICSel e@(IAps (ICon i (ICSel {})) _ a@(_:_)) =
          ([(i, aTypeConvE e $ iGetType e)], a)
      -- a selector is always applied to at least its object operand
      unfoldICSel e@(IAps (ICon _ (ICSel {})) _ []) =
          internalError ("AConv.unfoldICSel: ICSel applied to no arguments:\n" ++
                         ppReadable e)
      unfoldICSel e = ([], [e])

aExpr (IAps (ICon _ (ICCon { iConType = ITAp _ t, conTagInfo = cti })) _ _) | t == itBit1 =
        return $ aSBool (conNo cti /= 0)
aExpr e@(IAps (ICon i (ICForeign { fName = name, isC = isC, foports = Nothing})) ts es) = do
        es' <- mapM aSExpr es
        when isC $
            checkGenNoDepArgs (getPosition i)
                "Calling a foreign function with a loop-index-dependent argument inside a symbolic-length Vector" es'
        return $ AFunCall (aTypeConvE e (iGetType e)) i name isC es'
aExpr e@(IAps (ICon i (ICForeign { fName = name, isC = False, foports = (Just ops)})) ts es) = do
        es' <- mapM aMethodArgExpr es
        checkGenNoDepArgs (getPosition i)
            "Calling a noinline foreign function with a loop-index-dependent argument inside a symbolic-length Vector" es'
        let ns = [ n | ITNum n <- ts ]
        let t = aTypeConvE e (iGetType e)
            -- because Classic allows foreign functions to be declared,
            -- we need to check if this is a genwrap generated function
            i' = if isGenId i
                 then dropGenSuffixId i
                 else i
        when (length ns /= length ts || any (not . isConcreteSize) (aTypeSizes t) ||
              any (any (not . isConcreteSize) . aTypeSizes . aType) es') $
            let attrWord = if isClassic () then "the `{-# verilog #-}' pragma" else "the synthesize attribute"
            in  throwError (getPosition i,
                            ESizePolyUnsupported
                              "Classic `foreign' Verilog function with a port list applied at a symbolic bit width"
                              []
                              ("Use a fixed-width foreign Verilog function, import the module via `import \"BVI\"', or remove " ++
                               attrWord ++ " so the module is specialized per call site."))
        --traceM("AFunCall2: " ++ name)
        if isZeroSizedAType t
          then return $ aZeroExpr i' t
          else return $ ANoInlineFunCall t i'
                          (ANoInlineFun name ns ops Nothing) es'

aExpr e@(IAps (ICon i _) _ _) | i == idPrimPair = do
        let at = aTypeConvE e (iGetType e)
        aes <- aTupleExpr e
        return (ATuple at aes)

aExpr e@(ICon v (ICModPort { iConType = t })) = return (ASPort (aTypeConvE e t) v)
aExpr e@(ICon v (ICModParam { iConType = t })) = return (ASParam (aTypeConvE e t) v)
aExpr e@(ICon v (ICMethArg { iConType = t })) = return (ASPort (aTypeConvE e t) v)
aExpr (ICon i (ICValue { iValDef = e })) = aEDef i e []
-- ^this destroys defprops, add them back with "union" in aEDef.
aExpr e@(ICon id (ICInt { iConType = t, iVal = i })) = return $ ASInt id (aTypeConvE e t) i
aExpr e@(ICon cid (ICSize { iConType = t, iSizeVal = sz })) =
    case aTypeConvE e t of
      ATBit dstSz -> aSizeToAExprM cid (getPosition cid) dstSz (ASize sz)
      at -> internalError ("AConv.aExpr: non-Bit ICSize type: " ++ ppReadable (cid, at, sz))
aExpr e@(ICon id (ICReal { iConType = t, iReal = r})) = return $ ASReal id (aTypeConvE e t) r
aExpr e@(ICon id (ICString { iConType = t, iStr = s })) = return $ ASStr id (aTypeConvE e t) s
aExpr e@(ICon _ (ICChar { })) =
  internalError ("aExpr: ICChar: " ++ ppReadable e)
aExpr e@(ICon id (ICUndet { iConType = t, iuKind = u, imVal = mv })) | t /= itString = --trace ("ICAny: " ++ ppDebug e) $
  do mv' <- forM mv aSExpr
     return (ASAny (aTypeConvE e t) mv')
aExpr e@(ICon id (ICUndet { iConType = t })) | t == itString =
  throwError (getPosition id, EGeneric "Attempt to use a raw undetermined string")

aExpr e@(ICon i (ICForeign { iConType = t, fName = name, isC = isC, foports = Nothing})) =
        --trace("AFunCall3: " ++ name) $
        return $ AFunCall (aTypeConvE e t) i name isC []
aExpr e@(ICon i (ICForeign { iConType = t, fName = name, isC = False, foports = (Just ops)})) = do
        let at = aTypeConvE e t
            i' = if isGenId i
                 then dropGenSuffixId i
                 else i
        --traceM("AFunCall4: " ++ name)
        if isZeroSizedAType at
          then return $ aZeroExpr i' at
          else return $ ANoInlineFunCall at i'
                          (ANoInlineFun name [] ops Nothing) []
aExpr e@(IAps (ICon _ (ICUndet { })) _ _) =
    internalError ("AConv.ICUndet application " ++ ppReadable e)

aExpr e@(ICon _ (ICClock { iConType = itClock, iClock = c})) = do
  let at = aTypeConvE e itClock
  ac <- aClock c
  return (ASClock at ac)

aExpr e@(ICon _ (ICReset { iConType = t, iReset = r})) =
   do let at = aTypeConvE e t
      ar <- aReset r
      return (ASReset at ar)

aExpr e@(ICon _ (ICInout { iConType = it, iInout = i})) | (isitInout_ it) = do
  let sz = getInout_Size it
      at = aTInout_ (ASize sz)  -- aTypeConv e it
  ai <- aInout i
  return (ASInout at ai)

aExpr (ICon i _) | i == idPrimUnit = return $ ASInt i (ATBitC 0) (ilDec 0)

aExpr e = internalError
              ("AConv.aExpr at " ++ ppString p ++ ":" ++ ppReadable e ++ "\n" ++
               (show p) ++ ":" ++ (showTypeless e))
    where p = getIExprPosition e

aTupleExpr :: IExpr a -> M [AExpr]
aTupleExpr (IAps (ICon i _) [t1, t2] [e1, e2]) | i == idPrimPair = do
        ae1 <- aSExpr e1
        ae2 <- aTupleExpr e2
        return (ae1:ae2)
aTupleExpr (ICon i _) | i == idPrimUnit = return []
aTupleExpr e = fmap (:[]) (aSExpr e)

-- the PrimFst/PrimSnd selectors that project an element out of a
-- tuple-returning method's result
isTupleSelector :: Id -> Bool
isTupleSelector s = s == idPrimFst || s == idPrimSnd

aSelExpr :: [(Id, AType)] -> [IExpr a] -> M AExpr

-- value part of ActionValue task without arguments
aSelExpr [(m, t)] [(ICon i (ICForeign {fName = name,
                                       isC = isC,
                                       foports = Nothing,
                                       fcallNo = mn}))]
    | m == idAVValue_ =
    let n = case (mn) of
                Nothing -> internalError
                               ("aExpr: avValue_ on ICForeign without fcallNo")
                Just val -> val
    in
        return (ATaskValue t i name isC n)

-- value part of ActionValue task with arguments
aSelExpr [(m, t)] [(IAps (ICon i (ICForeign {fName = name,
                                             isC = isC,
                                             foports = Nothing,
                                             fcallNo = mn})) fts fes)]
    | m == idAVValue_ =
    let n = case (mn) of
                Nothing -> internalError
                               ("aExpr: avValue_ on ICForeign without fcallNo")
                Just val -> val
    in
        -- the value side carries no arguments
        -- the cookie "n" will connect it back up to the action side
        return (ATaskValue t i name isC n)

-- A port selected (via PrimFst/PrimSnd) from a value method that returns a
-- tuple.  The value method still carries its arguments.  The number of PrimSnd
-- selectors skipped to reach the method is the 0-based output port index.
aSelExpr sels (ICon i (ICStateVar { }) : es)
    | (pfx@((_, atype) : _), [(m, atypeTup)]) <- span (isTupleSelector . fst) sels = do
  i' <- transId i
  es' <- mapM aMethodArgExpr es
  when (not (null es')) $
      checkGenNoDepArgs (getPosition m)
          "Calling a submodule value method with a loop-index-dependent argument inside a symbolic-length Vector" es'
  let idx = toInteger $ length (filter ((== idPrimSnd) . fst) pfx)
  if isZeroSizedAType atype
    then return $ aZeroExpr i atype
    else return $ ATupleSel atype (AMethCall atypeTup i' m es') (idx + 1)

-- The value part of an ActionValue method, either bare or with a port selected
-- (via PrimFst/PrimSnd) from a tuple-returning method.  The arguments were
-- dropped in IExpand, so none should remain.  When there are leading
-- PrimFst/PrimSnd selectors, the number of PrimSnd selectors is the 0-based
-- output port index.
aSelExpr sels base@(ICon i (ICStateVar { }) : es)
    | (pfx, [(iav, atypeTup), (m, _)]) <- span (isTupleSelector . fst) sels
    , iav == idAVValue_ = do
  i' <- transId i
  when (not (null es)) $
      internalError ("AConv.aExpr actionvalue value with args " ++
                     ppReadable sels ++ "\n" ++ ppReadable base)
  let meth = AMethValue atypeTup i' m
  case pfx of
    -- bare ActionValue output.
    -- Defensively fold zero-width results (including all-zero tuples).
    [] -> return $ if isZeroSizedAType atypeTup
                   then aZeroExpr i atypeTup
                   else meth
    -- a port selected from a tuple-returning ActionValue method
    ((_, atype) : _) -> do
      let idx = toInteger $ length (filter ((== idPrimSnd) . fst) pfx)
      return $ if isZeroSizedAType atype
               then aZeroExpr i atype
               else ATupleSel atype meth (idx + 1)

-- value method
aSelExpr [(m, atype)] (ICon i (ICStateVar { }) : es) = do
  i' <- transId i
  -- one AExpr per source argument; SplitPorts args are ATuple AExprs
  args <- mapM aMethodArgExpr es
  when (not (null args)) $
      checkGenNoDepArgs (getPosition m)
          "Calling a submodule value method with a loop-index-dependent argument inside a symbolic-length Vector" args
  if isZeroSizedAType atype
    then return $ aZeroExpr i atype
    else return $ AMethCall atype i' m args

aSelExpr [(m, _)] [ICon i (ICClock { iClock = c })] | m == idClockGate = do
        ac <- aClock c
        return (aclock_gate ac)
-- XXX This is here because aClock calls aSExpr on the oscillator.  However,
-- XXX that should be the only place where an osc ever appears in an expr.
aSelExpr [(m, _)] [ICon i (ICClock { iClock = c })] | m == idClockOsc = do
        ac <- aClock c
        return (aclock_osc ac)

-- tuple (fst/snd) selection from the result of a noinline (foreign) function.
-- The foreign call produces the combined result value; ATupleSel picks out
-- the element.  The element index is the number of "snd" selectors in the
-- chain (a flat tuple (a,b,c) is the right-nested pairs (a,(b,c)), so the
-- k-th element is reached by k snds followed by an fst).
aSelExpr sels@(_:_) [fcall]
    | all ((\ s -> s == idPrimFst || s == idPrimSnd) . fst) sels
    , isForeignFunCall fcall = do
  let (selId, atype) = headOrErr "AConv.aSelExpr: foreign sel" sels
  if isZeroSizedAType atype
    then return $ aZeroExpr selId atype
    else do
      fcall' <- aExpr fcall
      let idx = genericLength (filter ((== idPrimSnd) . fst) sels)
      return $ ATupleSel atype fcall' (idx + 1)
  where isForeignFunCall (ICon _ (ICForeign { foports = Just _ })) = True
        isForeignFunCall (IAps (ICon _ (ICForeign { foports = Just _ })) _ _) = True
        isForeignFunCall _ = False

aSelExpr sels base = internalError
              ("AConv.aSelExpr:" ++
               ppReadable sels ++ "\n" ++ ppReadable base)


aEDef :: Id -> IExpr a -> [DefProp] -> M AExpr
aEDef i e ps = do
        da <- getDA
        -- traceM $ "aEDef " ++ ppReadable (i,e,ps)
        case M.lookup i da of
         Just (a, _) -> do
           return a
         Nothing -> do
            -- traceM $ "not found"
            a <- aSExpr e
            addDA i a ps
            return a

aTypeConv :: Id -> IType -> AType
aTypeConv _ (ITAp (ITCon b _ _) n) | b == idBit && isNumericIType n = ATBit (ASize n)
aTypeConv _ (ITAp (ITCon i _ _) n) | i == idInout_ && isNumericIType n = ATAbstract idInout_ [ASize n]
aTypeConv a (ITAp (ITCon r _ _) elem_ty) | r == idPrimArray =
    -- no way to get the size
    internalError("aTypeConv: array: " ++ ppReadable a)
aTypeConv a t@(ITAp (ITAp (ITCon p _ _) _) _) | p == idPrimPair =
  ATTuple (aTupleTypesConv a t)
aTypeConv _ t | t == itReal = ATReal
aTypeConv _ t | t == itString = ATString Nothing
-- Deal with AVs
aTypeConv a (ITAp (ITCon i _ _) t) | i == idActionValue_ =
    aTypeConv a t
aTypeConv a (ITCon i _ _) | i == idPrimUnit = ATBitC 0
aTypeConv _ t = abs t []
  where abs (ITCon i _ _) ns = ATAbstract i (reverse ns)
        abs (ITAp t _) ns = abs t ns
        abs _ _ = -- ATAbstract idBit []        -- XXX what's this
                  internalError ("aTypeConv|" ++ show t)

-- This is a variation of "aTypeConv" that is only used by "aExpr".
-- A String expression can be used to determine the size of the ATString type.
--
aTypeConvE :: IExpr a -> IType -> AType
aTypeConvE _ (ITAp (ITCon b _ _) n) | b == idBit && isNumericIType n = ATBit (ASize n)
aTypeConvE _ (ITAp (ITCon i _ _) n) | i == idInout_ && isNumericIType n = ATAbstract idInout_ [ASize n]
aTypeConvE a (ITAp (ITCon r _ _) elem_ty) | r == idPrimArray =
  -- XXX we could examine the expression and find the type
  -- XXX but this func isn't used to get the type of PrimBuildArray
  internalError ("aTypeConv: array: " ++ ppReadable a)
aTypeConvE _ t@(ITAp (ITAp (ITCon p _ _) _) _) | p == idPrimPair =
  ATTuple (aTupleTypesConv p t)
aTypeConvE a t | t == itReal = ATReal
aTypeConvE a t | t == itString =
  case a of
    (ICon _ (ICString _ s)) -> ATString (Just (SizeConst (genericLength s)))
    otherwise               -> ATString Nothing
aTypeConvE a (ITCon i _ _) | i == idPrimUnit = ATBitC 0
aTypeConvE a t = abs t []
  where abs (ITCon i _ _) ns = ATAbstract i (reverse ns)
        abs (ITAp t _) ns = abs t ns
        abs _ _ = -- ATAbstract idBit []        -- XXX what's this
                  internalError ("aTypeConvE|" ++ show t)

aTupleTypesConv :: Id -> IType -> [AType]
aTupleTypesConv _ t | t == itPrimUnit = []
aTupleTypesConv a (ITAp (ITAp (ITCon p _ _) t1) t2) | p == idPrimPair =
  aTypeConv a t1 : aTupleTypesConv a t2
aTupleTypesConv a t = [aTypeConv a t]

realPrim :: PrimOp -> Bool
realPrim p = p `elem`
        [
         PrimSignExt, PrimZeroExt, PrimTrunc,
         PrimExtract, PrimConcat,
         PrimIf, PrimCase,
         PrimBuildArray, PrimArrayDynSelect,
         PrimRange,
         -- not primArith because not Bit n -> Bit n -> Bit n
         PrimMul, PrimQuot, PrimRem
        ] ++ primAriths ++ primCmps ++ primBools ++ primStrings
primAriths :: [PrimOp]
primAriths = [ PrimAdd, PrimSub, PrimAnd, PrimOr, PrimXor,
               PrimSL, PrimSRL, PrimSRA,
               PrimInv, PrimNeg ]
primBools :: [PrimOp]
primBools = [ PrimBAnd, PrimBOr, PrimBNot ]
primCmps :: [PrimOp]
primCmps = [ PrimEQ, PrimEQ3,
             PrimULE, PrimULT,
             PrimSLE, PrimSLT ]
primStrings :: [PrimOp]
primStrings = [ PrimStringConcat ]

-- Many primops are associative, but if we reassociate we might rebalance a carefully
-- set up tree of computations.
--assocPrims = [ PrimAdd, PrimAnd, PrimOr, PrimXor, PrimConcat, PrimBAnd, PrimBOr ]
assocPrims :: [PrimOp]
assocPrims = [ PrimConcat ]

joinOp :: PrimOp -> IExpr a -> [IExpr a]
joinOp p (IAps (ICon _ (ICPrim { primOp = p' })) _ es) | p == p' = es
joinOp _ e = [e]

sumStrSizes :: [AExpr] -> Maybe ASize
sumStrSizes []     = Just (SizeConst 0)
sumStrSizes (e:es) = do n  <- case (aType e) of
                                (ATString sz) -> sz
                                otherwise       -> Nothing
                        n' <- sumStrSizes es
                        return (aSizeAdd n n')

{-
aPrim :: AType -> PrimOp -> AExpr -> AExpr
aPrim t p es | p `elem` assocPrims = APrim _ t p (concatMap join es)
  where join (APrim _ t' p' es) | t == t' && p == p' = es
        join e = [e]
aPrim t p es = APrim _ t p es
-}

-- Rather than have a separate arm of aExpr for every PrimOp,
-- we have one general arm that uses this function to determine the type
--
primType :: PrimOp -> [IType] -> [AExpr] -> AType
primType PrimIf _ [_, e2, e3] =
    let t2 = aType e2
        t3 = aType e3
    in  if (isStringType t2)
        then unifyStringTypes [t2, t3]
        else t2
primType PrimCase _ (_:d:ps) =
    let ces = makePairs ps
        arm_ts = map (aType . snd) ces
        dflt_t = aType d
    in  if (isStringType dflt_t)
        then unifyStringTypes (dflt_t:arm_ts)
        else dflt_t
primType PrimConcat _ es = ATBit (foldr aSizeAdd (SizeConst 0) (map (unbit . aType) es))
    where unbit (ATBit width) = width
          unbit _ = internalError "concatenation of abstract types in AConv.primType"
primType PrimMul ts _ = ATBit (getNum (lastOrErr "AConv.primType PrimMul" ts))
    where getNum t | isNumericIType t = ASize t
          getNum _ = internalError "multiplication of abstract types in AConv.primType"
primType PrimQuot ts _ = ATBit (getNum (headOrErr "AConv.primType PrimQuot" ts))
    where getNum t | isNumericIType t = ASize t
          getNum _ = internalError "quotient of abstract types in AConv.primType"
primType PrimRem ts _ = ATBit (getNum (lastOrErr "AConv.primType PrimRem" ts))
    where getNum t | isNumericIType t = ASize t
          getNum _ = internalError "remainder of abstract types in AConv.primType"
primType p _ _ | p `elem` (primBools ++ primCmps) = ATBitC 1
primType p _ (e:_) | p `elem` primAriths || p == PrimRange = aType e
primType (PrimStringConcat) _ es@(_:_) = ATString (sumStrSizes es)
primType PrimBuildArray _ es =
    let sz = genericLength es
        ts = map aType es
        t0 = headOrErr "AConv.primType: size zero array" ts
        elem_ty = if (isStringType t0)
                  then unifyStringTypes ts
                  else t0
    in  ATArray (SizeConst sz) elem_ty
primType PrimArrayDynSelect _ (arr:_) =
    case (aType arr) of
      ATArray _ t -> t
      _ -> internalError ("primType: array select: " ++ ppReadable arr)
primType p ts xs = internalError ("primType " ++ ppReadable (p, ts, xs))

aAction :: ARuleId -> IExpr a -> M [AAction]
aAction s a = aAction' s iTrue a

aAction' :: ARuleId -> IExpr a -> IExpr a -> M [AAction]
aAction' s cond a = do
   result <- mapM (aAction1 s cond) (flatAction a)
   return (concat result)

aAction1 :: ARuleId -> IExpr a -> IExpr a -> M [AAction]
-- A hack to handle polymorphic methods (e.g. printBit)
aAction1 r cond (IAps (IAps f _ es1) _ es2) = aAction1 r cond (IAps f [] (es1++es2))

-- action part of ActionValue task without arguments
aAction1 _ cond a@(IAps (ICon avAction_ (ICSel { })) _
                        ((ICon i (ICForeign {iConType = ity,
                                             fName = name,
                                             isC = isC,
                                             foports = Nothing,
                                             fcallNo = mn})) : es))
   | avAction_ == idAVAction_ = do
   let n = case (mn) of
              Nothing -> internalError
                           ("aAction1: avAction_ on ICForeign without fcallNo")
              Just val -> val
       value_type = aTypeConv i (snd (itGetArrows ity))
   when (not (null es)) $
       internalError ("aAction1: too many arguments to avAction_: " ++
                      ppReadable es)
   cond' <- aSExpr cond
   return [(ATaskAction i name isC n [cond'] Nothing value_type False)]

-- action part of ActionValue task with arguments
aAction1 _ cond a@(IAps (ICon avAction_ (ICSel { })) _
                        ((IAps (ICon i (ICForeign {iConType = ity0,
                                                   fName = name,
                                                   isC = isC,
                                                   foports = Nothing,
                                                   fcallNo = mn})) fts fes) : es))
   | avAction_ == idAVAction_ = do
   let n = case (mn) of
              Nothing -> internalError
                           ("aAction1: avAction_ on ICForeign without fcallNo")
              Just val -> val
       -- allow for polymorphic foreign functions
       ity = itInst ity0 fts
       value_type = aTypeConv i (snd (itGetArrows ity))
   when (not (null es)) $
       internalError ("aAction1: too many arguments to avAction_: " ++
                      ppReadable es)
   cond' <- aSExpr cond
   fes'   <- mapM aSExpr fes
   return [(ATaskAction i name isC n (cond' : fes') Nothing value_type False)]

aAction1 r cond a@(IAps (ICon avAction_ (ICSel { })) _ es) | avAction_ == idAVAction_ =
   case es of
       -- if the selection is on a method call, then recurse on the method call
       [e@(IAps (ICon m (ICSel { })) _ (ICon i (ICStateVar { }) : method_es))]
           -> aAction1 r cond e
       -- anything else is invalid
       [e] -> internalError
               ("aAction1: avAction_ called on non-primitive actionvalue\n" ++
                "e = " ++ show e)
       _ -> internalError "aAction1: avAction_ with wrong number of arguments"

aAction1 _ cond (IAps (ICon m (ICSel { })) _ (ICon i (ICStateVar { }) : es)) = do
        cond' <- aSExpr cond
        -- One AExpr per source argument.  aSExpr produces an ATuple AExpr
        -- for a SplitPorts argument whose IExpr is a PrimPair; consumers
        -- that walk individual hardware ports match on ATuple to split
        -- those tuples back into per-port AExprs.
        es' <- mapM aMethodArgExpr es
        i' <- transId i
        return [ACall i' m (cond' : es')]

aAction1 _ cond (IAps (ICon i (ICForeign { fName = name, isC = isC, foports = Nothing })) ts es) = do
        cond' <- aSExpr cond
        es' <- mapM aSExpr es
        -- XXX should this ever happen?
        -- assume we do not need applied types,
        -- the foreign function is truly polymorphic
        --let ns = [ n | ITNum n <- ts ]
        return [AFCall i name isC (cond' : es') False]

-- noinline functions returning Action are not synthesizable, so this
-- branch is not needed
--aAction1 _ cond (IAps (ICon i (ICForeign { fName = name, isC = False, foports = Just ops })) ts es) = ...

-- special case for 0 argument foreign calls
aAction1 _ cond (ICon i (ICForeign { fName = name, isC = isC, foports = Nothing })) = do
        cond' <- aSExpr cond
        return [AFCall i name isC [cond'] False]

aAction1 s cond (IAps (ICon _ (ICPrim { primOp = PrimIf })) _ [c, t, e]) = do
        flags <- getFlags
        t' <- aAction' s (iTransBoolExpr flags (c `ieAnd` cond)) t
        e' <- aAction' s (iTransBoolExpr flags ((ieNot c) `ieAnd` cond)) e
        return (t' ++ e')

{-
aAction1 s cond (ICon _ (ICPrim { primOp = PrimNoActions })) =
        return ([])
-}

-- XXX find a way to preserve the array in AAction
aAction1 s cond
    (IAps ic@(ICon i_sel (ICPrim { primOp = PrimArrayDynSelect }))
          ts@[_, idx_sz_ty@(ITNum idx_sz)]
          [e_arr, e_idx]) =
  case e_arr of
    (ICon i (ICValue { iValDef = e_arr' })) ->
        aAction1 s cond (IAps ic ts [e_arr', e_idx])
    (IAps (ICon _ (ICPrim { primOp = PrimBuildArray })) _ elem_es) -> do
        flags <- getFlags
        let ty_idx = aitBit idx_sz_ty
        -- number of arms is the min of the elems and the max index
        let max_idx = (2^idx_sz) - 1
            ncells = zip [0..max_idx] elem_es
        let mapFn (n, e_cell) = do
              let n_lit = iMkLitAt (getPosition i_sel) ty_idx n
                  c = iePrimEQ idx_sz_ty e_idx n_lit
              aAction' s (iTransBoolExpr flags (c `ieAnd` cond)) e_cell
        -- We assume that the default for out of range indexes is noAction
        concatMapM mapFn ncells
    _ -> internalError ("aAction1: unexpected array: " ++ ppReadable e_arr)

--aAction1 r cond e = internalError ("aAction1: " ++ ppReadable (r, cond, e))
-- for deeper tracing
aAction1 r cond e = internalError ("aAction1 end: " ++ ppReadable (r, cond, e) ++ "\n" ++ showTypeless e)

find :: AExpr -> AType -> Position -> M (AId, AType, AExpr)
find e t pos = do
        scopes <- gets acGenScopes
        let vs = S.fromList (aVars e)
        case findTargetGenScope vs scopes of
          Just idx -> findInGenScope False idx e t pos
          Nothing -> do
            m <- getMap
            case M.lookup (canonGenForKey e) m of
             Just ite -> return ite
             Nothing -> do
                    i <- newAIdFromAExpr pos e
                    addMap e i t
                    return (i, t, e)

-----

extractRules :: IRules a -> [IRule a]
extractRules (IRules sps rs) = rs

-----

-- #############################################################################
-- # The renaming has been moved to IEXpand so this can become an
-- # identity map now.
-- #############################################################################


makeIdMap :: [Id] -> IdMap
makeIdMap ids = M.fromList (zip ids ids)

-- makeIdMap :: [Id] -> IdMap
-- makeIdMap = M.fromList . concatMap numGroup . sortGroup le
--   where le i1 i2 = nonum (getIdString i1) <= nonum (getIdString i2)
--         nonum = reverse . tail . dropWhile isDigit . reverse
--         numGroup [i] = [(i, noNumId i)]
--         numGroup is = zipWith (\ i n -> (i, mkIdPost (noNumId i) (concatFString [fsUnderscore, mkNumFString n]))) is [0..]
--         noNumId i = mkId (getIdPosition i) (mkFString (nonum (getIdString i)))

trId :: IdMap -> Id -> Id
trId m i =
    case M.lookup i m of
    Just i' -> setIdPosition (getIdPosition i) i'
    Nothing -> internalError ("trId " ++ ppReadable i)

-----

-- XXX should insert runtime-error code when we truncate the indices on PrimExtract
eTrunc :: ErrorHandle -> Integer -> IExpr a -> IExpr a
eTrunc errh n e =
    case aTypeConvE e (iGetType e) of
      ATBitC k | k > n ->
          let e' = IAps (icSelect noPosition) [ITNum n, ITNum 0, ITNum k] [e]
          in  fst (iTransExpr errh e')
      ATBit _ -> e
      _ -> internalError "AConv.eTrunc: unexpected type"

mkSimpleAExpr :: Position -> AExpr -> M AExpr
mkSimpleAExpr pos expr = case expr of
    ASInt {}   -> return expr
    ASDef {}   -> return expr
    ASPort {}  -> return expr
    ASParam {} -> return expr
    _ -> do
      noCSE <- ask
      (aid, ty, _) <- (if noCSE then findLocalParam else find) expr (aType expr) pos
      return (ASDef ty aid)

-- Resize a concrete-width `srcW`-bit AExpr to target width `dstSz` (signed or unsigned).
resizeAExpr :: Id -> Position -> Bool -> Integer -> ASize -> AExpr -> M AExpr
resizeAExpr cid _ _ _ (SizeConst 0) _ = return (ASInt cid (ATBitC 0) (ilDec 0))
resizeAExpr cid pos isSigned srcW dstSz e
  | SizeConst k <- dstSz, k == srcW = return e
  | otherwise = do
      e' <- mkSimpleAExpr pos e
      let extOp = if isSigned then PrimSignExt else PrimZeroExt
          hiIdx = case dstSz of
                    SizeConst k -> aNat (k - 1)
                    _           -> sizeToAExpr (aSizeSub dstSz (SizeConst 1))
      case dstSz of
        SizeConst k | k < srcW  -> return (APrim cid (ATBit dstSz) PrimExtract [e', hiIdx, aNat 0])
                    | otherwise -> return (APrim cid (ATBit dstSz) extOp [e'])
        _ -> do
            wide <- mkSimpleAExpr pos (APrim cid (ATBit (aSizeAdd dstSz (SizeConst srcW))) extOp [e'])
            return (APrim cid (ATBit dstSz) PrimExtract [wide, hiIdx, aNat 0])

-- Lower a symbolic Integer expression (`itInteger`) straight to a 64-bit
-- two's-complement AExpr (`ATBitC 64`) over ASParams.
-- Returns `(isProvablyNonNeg, expr64)`.
aSymInt64 :: Id -> Position -> IExpr a -> M (Bool, AExpr)
aSymInt64 cid pos = go
  where
    opTy   = ATBitC 64
    zero64 = ASInt cid opTy (ilSizedDec 64 0)
    one64  = ASInt cid opTy (ilSizedDec 64 1)
    mkSimple = mkSimpleAExpr pos
    mkS ty op args = mkSimple (APrim cid ty op args)
    mkB    op args = mkS aTBool op args

    mkConst64 i n
      | n >= 0 && n < (1 `shiftL` 63) = ASInt i opTy (ilSizedDec 64 n)
      | otherwise                     = ASInt i opTy (ilSizedHex 64 (n `mod` (1 `shiftL` 64)))

    go (ICon _ (ICValue { iValDef = e })) = go e
    go (ICon i (ICInt { iVal = IntLit { ilValue = n } })) =
        return (n >= 0, mkConst64 i n)
    go (ICon i (ICSize { iSizeVal = sz })) =
        (,) True <$> aSizeToAExprM i pos (SizeConst 64) (ASize sz)
    go (ICon i (ICModParam _)) =
        return (False, ASParam opTy i)
    go (IAps (ICon i (ICPrim _ PrimIntegerNeg)) _ [e1]) = do
        (_, ea) <- go e1
        ea' <- mkSimple ea
        return (False, APrim i opTy PrimNeg [ea'])
    go (IAps (ICon i (ICPrim _ PrimIntegerLog2)) _ [e1]) = do
        (_, ea) <- withReaderT (const True) (go e1 >>= \(nn, x) -> (,) nn <$> mkSimple x)
        let clog32 = mkClog2AExpr (ATBitC 32) i ea
        clog32' <- mkSimple clog32
        return (True, APrim i opTy PrimZeroExt [clog32'])
    go (IAps (ICon i (ICPrim _ PrimIntegerAdd)) _ [e1, e2]) = do
        (nn1, ea) <- go e1; (nn2, eb) <- go e2
        ea' <- mkSimple ea; eb' <- mkSimple eb
        return (nn1 && nn2, APrim i opTy PrimAdd [ea', eb'])
    go (IAps (ICon i (ICPrim _ PrimIntegerSub)) _ [e1, e2]) = do
        (_, ea) <- go e1; (_, eb) <- go e2
        ea' <- mkSimple ea; eb' <- mkSimple eb
        return (False, APrim i opTy PrimSub [ea', eb'])
    go (IAps (ICon i (ICPrim _ PrimIntegerMul)) _ [e1, e2]) = do
        (nn1, ea) <- go e1; (nn2, eb) <- go e2
        ea' <- mkSimple ea; eb' <- mkSimple eb
        return (nn1 && nn2, APrim i opTy PrimMul [ea', eb'])
    go (IAps (ICon i (ICPrim _ PrimIntegerExp)) _ [e1, e2])
      | ICon _ (ICInt { iVal = IntLit { ilValue = 2 } }) <- e1 = do
        (_, eb) <- go e2
        eb' <- mkSimple eb
        return (True, APrim i opTy PrimSL [one64, eb'])
    go (IAps (ICon i (ICPrim _ op)) _ [e1, e2])
      | op `elem` [PrimIntegerQuot, PrimIntegerRem, PrimIntegerDiv, PrimIntegerMod] =
        goDiv i op e1 e2
    go (IAps (ICon i (ICPrim _ PrimIf)) _ [c, thn, els]) = do
        ec <- aSExpr c >>= mkSimple
        (nn1, et) <- go thn; (nn2, ee) <- go els
        et' <- mkSimple et; ee' <- mkSimple ee
        return (nn1 && nn2, APrim i opTy PrimIf [ec, et', ee'])
    go e = internalError ("AConv.aSymInt64: unexpected symbolic Integer expr: " ++ ppReadable e)

    goDiv i op e1 e2 = do
        let signAndAbs (ICon _ (ICValue { iValDef = e })) = signAndAbs e
            signAndAbs (ICon ci (ICInt { iVal = IntLit { ilValue = n } })) =
                return (Just (n < 0),
                        ASInt ci aTBool (ilBin (if n < 0 then 1 else 0)),
                        mkConst64 ci (abs n))
            signAndAbs x = do
                (nn, ex0) <- go x
                ex <- mkSimple ex0
                if nn
                  then return (Just False, ASInt i aTBool (ilBin 0), ex)
                  else do
                    s    <- mkB PrimExtract [ex, aNat 63, aNat 63]
                    negX <- mkS opTy PrimNeg [ex]
                    mag  <- mkS opTy PrimIf [s, negX, ex]
                    return (Nothing, s, mag)
            mkSel (Just True)  _  tE _  = return tE
            mkSel (Just False) _  _  fE = return fE
            mkSel Nothing      cE tE fE = return (APrim i opTy PrimIf [cE, tE, fE])
            xorSign True  e = (,) Nothing <$> mkB PrimBNot [e]
            xorSign False e = return (Nothing, e)
        (mSa, sa, absA) <- signAndAbs e1
        (mSb, sb, absB) <- signAndAbs e2
        if mSa == Just False && mSb == Just False
          then let aop = case op of { PrimIntegerQuot -> PrimQuot; PrimIntegerDiv -> PrimQuot; _ -> PrimRem }
               in  return (True, APrim i opTy aop [absA, absB])
          else do
            (mNegQ, negQ) <- case (mSa, mSb) of
              (Just ba, Just bb) -> return (Just (ba /= bb), ASInt i aTBool (ilBin (if ba /= bb then 1 else 0)))
              (Just ba, Nothing) -> xorSign ba sb
              (Nothing, Just bb) -> xorSign bb sa
              (Nothing, Nothing) -> mkB PrimEQ [sa, sb] >>= \eqS -> (,) Nothing <$> mkB PrimBNot [eqS]
            let signedOp aop mS s = do
                    v  <- mkS opTy aop [absA, absB]
                    nv <- mkS opTy PrimNeg [v]
                    mkSel mS s nv v
            case op of
              PrimIntegerQuot -> (,) False <$> signedOp PrimQuot mNegQ negQ
              PrimIntegerRem  -> (,) False <$> signedOp PrimRem  mSa   sa
              PrimIntegerDiv  -> do
                  q   <- mkS opTy PrimQuot [absA, absB]
                  r   <- mkS opTy PrimRem  [absA, absB]
                  rNz <- mkB PrimEQ [r, zero64] >>= \z -> mkB PrimBNot [z]
                  qAdj <- case mNegQ of
                    Just False -> return q
                    _ -> do
                      adj <- maybe (mkB PrimBAnd [negQ, rNz]) (const (return rNz)) mNegQ
                      q1  <- mkS opTy PrimAdd [q, one64]
                      mkS opTy PrimIf [adj, q1, q]
                  nv <- mkS opTy PrimNeg [qAdj]
                  (,) False <$> mkSel mNegQ negQ nv q
              PrimIntegerMod  -> do
                  r     <- mkS opTy PrimRem [absA, absB]
                  rZero <- mkB PrimEQ [r, zero64]
                  rSubB <- mkS opTy PrimSub [r, absB]
                  bSubR <- mkS opTy PrimSub [absB, r]
                  oppV  <- mkSel mSb sb rSubB bSubR >>= mkSimple
                  nr    <- mkS opTy PrimNeg [r]
                  sameV <- mkSel mSa sa nr r >>= mkSimple
                  nzV   <- mkSel mNegQ negQ oppV sameV >>= mkSimple
                  let resNonNeg = mSb == Just False
                  return (resNonNeg, APrim i opTy PrimIf [rZero, zero64, nzV])
              _ -> internalError ("AConv.aSymInt64.goDiv: unexpected op: " ++ show op)

-- Lower a symbolic size expression (`ICSize`) into an `AExpr` of target width `dst0`.
aSizeToAExprM :: Id -> Position -> ASize -> ASize -> M AExpr
aSizeToAExprM cid pos dst0 sz0 = go dst0 sz0
  where
    mkSimple = mkSimpleAExpr pos
    mkS ty op args = mkSimple (APrim cid ty op args)
    mkB    op args = mkS aTBool op args
    opWidthOf dstSz = case dstSz of { SizeConst k | k > 64 -> k; _ -> 64 }
    resizeExpr = resizeAExpr cid pos

    constAtWidth (SizeConst 0) _ = return (ASInt cid (ATBitC 0) (ilDec 0))
    constAtWidth (SizeConst w) n =
        return (ASInt cid (ATBitC w) (ilSizedDec w (n `mod` (1 `shiftL` fromInteger w))))
    constAtWidth dstSz n
      | n == 0 || n == 1 || n == -1 = return (ASInt cid (ATBit dstSz) (ilDec n))
      | otherwise =
          let (isNeg, cw, val) =
                if n > 1
                then (False, log2 (n + 1), n)
                else let c = 1 + log2 (-n)
                     in  (True, c, n `mod` (1 `shiftL` fromInteger c))
          in  resizeExpr isNeg cw dstSz (ASInt cid (ATBitC cw) (ilSizedDec cw val))

    binAt dstSz op a b =
        (\ea eb -> APrim cid (ATBit dstSz) op [ea, eb])
        <$> (go dstSz a >>= mkSimple)
        <*> (go dstSz b >>= mkSimple)

    go (SizeConst 0) _ = return (ASInt cid (ATBitC 0) (ilDec 0))
    go dstSz (ASize t) = case t of
      ITNum n -> constAtWidth dstSz n
      ITVar v -> resizeExpr False 64 dstSz (ASParam aTSize v)
      ITAp (ITAp (ITCon op _ _) a) b
        | op == idTAdd -> binAt dstSz PrimAdd (ASize a) (ASize b)
        | op == idTSub -> binAt dstSz PrimSub (ASize a) (ASize b)
        | op == idTMul -> binAt dstSz PrimMul (ASize a) (ASize b)
        | op == idTDiv ->
            let opW = opWidthOf dstSz
                num = aSizeSub (aSizeAdd (ASize a) (ASize b)) (SizeConst 1)
            in  binAt (SizeConst opW) PrimQuot num (ASize b) >>= resizeExpr False opW dstSz
        | op == idTMax -> goMinMax dstSz True  (ASize a) (ASize b)
        | op == idTMin -> goMinMax dstSz False (ASize a) (ASize b)
      ITAp (ITCon op _ _) a
        | op == idTLog -> do
            let opW = opWidthOf dstSz
            ea <- withReaderT (const True) (go (SizeConst opW) (ASize a) >>= mkSimple)
            resizeExpr False 32 dstSz (mkClog2AExpr (ATBitC 32) cid ea)
        | op == idTExp ->
            (\one ea -> APrim cid (ATBit dstSz) PrimSL [one, ea])
            <$> (constAtWidth dstSz 1 >>= mkSimple)
            <*> (go (SizeConst 32) (ASize a) >>= mkSimple)
      _ -> internalError ("AConv.aSizeToAExprM: unexpected numeric IType: " ++ ppReadable t)

    goMinMax dstSz isMax a b = do
        let opW = opWidthOf dstSz
        ea <- go (SizeConst opW) a >>= mkSimple
        eb <- go (SizeConst opW) b >>= mkSimple
        cmp <- mkB PrimULT [ea, eb]
        resizeExpr False opW dstSz
            (APrim cid (ATBitC opW) PrimIf [cmp, if isMax then eb else ea, if isMax then ea else eb])
