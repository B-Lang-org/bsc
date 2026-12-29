module ACheck(aMCheck, aSMCheck, aSignalCheck, aSMethCheck) where

import PPrint
import IntLit
import ErrorUtil(internalError)
import Prim
import ASyntax
import ASyntaxUtil
import Pragma(defPropsIsLocalParam)
import VModInfo(VArgInfo(..), VName(..), isParam, vArgs)
import BackendNamingConventions(isRegInst)
import Params(isConstAExpr, isConstOp)
import Data.Maybe(isNothing)
import qualified Data.Map as M
import qualified Data.Set as S
import qualified Data.List as L
import Data.List(genericLength)
import PreIds(idInout_)
import Debug.Trace

-- type check the the state elements, definitions, rules and interface
aMCheck :: APackage -> Bool
aMCheck apkg =
        all (chkAVInst defMap hasSizeParams) (apkg_state_instances apkg)
        && all chkADef (apkg_local_defs apkg)
        && all chkARule (apkg_rules apkg)
        && all chkAIface (apkg_interface apkg)
  where hasSizeParams = not (null (apkg_size_params apkg))
        defMap = M.fromList [ (i, d) | d@(ADef i _ _ _) <- apkg_local_defs apkg ]

-- type check the state elements, definitions and foreign function calls
-- scheduled package
aSMCheck :: ASPackage -> Bool
aSMCheck asp =
        all (chkAVInst defMap hasSizeParams) (aspkg_state_instances asp)
        && all chkADef (aspkg_values asp)
        && all chkADef (aspkg_inout_values asp)
        && all chkAForeignBlock (aspkg_foreign_calls asp)
        && chkDupWires asp
  where hasSizeParams = not (null (aspkg_size_params asp))
        defMap = M.fromList [ (i, d) | d@(ADef i _ _ _) <- aspkg_values asp ]

-- make sure a wire is never defined twice in an ASPackage
chkDupWires :: ASPackage -> Bool
chkDupWires asp = tracePP "chkDupWires" dup_set (S.null dup_set)
  where (dup_set, _) = L.foldl' step_sets (S.empty, S.empty) all_names
        step_sets (dup_set, name_set) i | i `S.member` name_set = (S.insert i dup_set, name_set)
                                        | otherwise = (dup_set, S.insert i name_set)
        def_names  = [ i | ADef i _ _ _ <- aspkg_values asp ]
        state_outs = map fst (aspkg_state_outputs asp)
        params     = aspkg_size_params asp ++ map fst (aspkg_parameters asp)
        inputs     = map fst (aspkg_inputs asp)
        inouts     = map fst (aspkg_inouts asp)
        all_names  = def_names ++ state_outs ++ params ++ inputs ++ inouts

-----

chkAVInst :: M.Map AId ADef -> Bool -> AVInst -> Bool
chkAVInst defMap hasSizeParams aa =
  let
      -- Verify a parameter expression is constant, resolving DefP_LocalParam
      -- helpers (and, for inlined register init values in size-parameterized
      -- modules, wire helpers) cycle-safely against defMap.  The answer for
      -- a definition is kept, since many paths can lead to one definition.
      isConstViaDefs allowWireDef e0 = fst (go allowWireDef defMap S.empty M.empty e0)
        where
          go aw dmap vis memo e = case e of
              ASDef _ i
                | Just b <- M.lookup i memo -> (b, memo)
                | S.member i vis -> (False, memo)
                | Just (ADef _ _ rhs props) <- M.lookup i dmap
                , defPropsIsLocalParam props || aw ->
                    let (b, memo') = go aw dmap (S.insert i vis) memo rhs
                    in  (b, M.insert i b memo')
                | otherwise -> (not aw && isConstAExpr [] e, memo)
              APrim _ _ op es
                | isConstOp op -> goAll aw dmap vis memo es
                | otherwise    -> (False, memo)
              AFunCall _ _ fn False es | fn == clog2FunName -> goAll aw dmap vis memo es
              AGenFor _ _ _ kind body lds | aw ->
                  -- the accumulator is an ASParam, which counts as constant;
                  -- the seed and the base are checked below
                  let dmap' = M.union (M.fromList [ (i, d) | d@(ADef i _ _ _) <- lds ]) dmap
                      (okK, m1) = goAll True dmap vis memo (genKindExprs kind)
                  in  if not okK then (False, m1)
                      else let (okB, m2) = go True dmap' vis m1 body
                           in  if not okB then (False, m2)
                               else goAll True dmap' vis m2 [ de | ADef _ _ de _ <- lds ]
              _ -> (isConstAExpr [] e, memo)
          goAll _ _ _ memo [] = (True, memo)
          goAll aw dmap vis memo (x:xs) =
              let (b, memo') = go aw dmap vis memo x
              in  if b then goAll aw dmap vis memo' xs else (False, memo')

      chkParam (ai, e) =
          let t = chkAExpr e
              allowWireDef = isRegInst aa && hasSizeParams && ai == Param (VName "init")
          in  isConstViaDefs allowWireDef e && (isBit t || isString t || isReal t)
      paramArgs = [ p | p@(ai, _) <- zip (vArgs (avi_vmi aa)) (avi_iargs aa), isParam ai ]
  in
    (tracePP "chkAVInst Params" aa $ all chkParam paramArgs) &&
    (tracePP "chkAVInst Ports"  aa $ all (isBitOrInout_ . chkAExpr) (getPorts aa)) &&
    (tracePP "chkAVInst Clocks" aa $ all (isClock . chkAExpr) (getClocks aa)) &&
    (tracePP "chkAVInst Resets" aa $ all (isReset . chkAExpr) (getResets aa)) &&
    (tracePP "chkAVInst Inouts" aa $ all (isInout_ . chkAExpr) (getInouts aa))


chkADef :: ADef -> Bool
chkADef aa@(ADef _ t e _) =
    let et = chkAExpr e
    in if eqAType t et
        then True
        else internalError ("chkADef "
                ++ ppReadable aa
                ++ ": (" ++ show aa ++ ") "
                ++ ppReadable t ++ " /= " ++ ppReadable et)

chkARule :: ARule -> Bool
chkARule aa@(ARule _ _ _ _ p as asmps _) =
    tracePP "chkARule" aa $ chkAExpr p == aTBool && all chkAAction as && all chkAAssumption asmps

chkAAssumption :: AAssumption -> Bool
chkAAssumption aa@(AAssumption p as) =
    tracePP "chkAAssumption" aa $ chkAExpr p == aTBool && all chkAAction as

chkAIface :: AIFace -> Bool
chkAIface aa@(AIDef { aif_value = d,
                      aif_assumps = asmps  }) =
    tracePP "chkAIface AIDef" aa $ chkADef d && all chkAAssumption asmps

chkAIface aa@(AIAction { aif_body = rs }) =
    tracePP "chkAIface AIAction" aa $ all chkARule rs

chkAIface aa@(AIActionValue { aif_value = d, aif_body = rs }) =
    tracePP "chkAIface AIActionValue" aa $ (all chkARule rs) && (chkADef d)

chkAIface aa@(AIClock { aif_clock = c }) =
    tracePP "chkAIface AIClock" aa $ chkAClock c

chkAIface aa@(AIReset { aif_reset = r }) =
    tracePP "chkAIface AIReset" aa $ chkAReset r

chkAIface aa@(AIInout { aif_inout = r }) =
    tracePP "chkAIface AIInout" aa $ chkAInout r

chkCond :: AType -> Bool
chkCond = isBit1

-- A method argument must either be a Bit-typed expression (a single
-- hardware input port) or an ATuple of Bit-typed elements (one per
-- hardware input port, for SplitPorts arguments).
chkMethArg :: AExpr -> Bool
chkMethArg e = case chkAExpr e of
                 ATTuple ts -> all isBit ts
                 t          -> isBit t

chkAAction :: AAction -> Bool
chkAAction aa@(ACall i m (c:es)) =
    tracePP "chkAAction ACall" aa $
        all chkMethArg es && chkCond (chkAExpr c)
chkAAction afc@(AFCall { aact_objid = i, aact_args = (c:es) }) =
    tracePP "chkAAction AFCall" afc $
        chkCond (chkAExpr c) && all (isForeignArg . chkAExpr) es
chkAAction ata@(ATaskAction { aact_args = (c:es) }) =
    tracePP "chkAAction ATaskAction" ata $
        chkCond (chkAExpr c) && all (isForeignArg . chkAExpr) es
chkAAction _ = False

chkAForeignBlock :: AForeignBlock -> Bool
chkAForeignBlock (clks, fcalls) = all chkAForeignCall fcalls

chkAForeignCall :: AForeignCall -> Bool
chkAForeignCall afc@(AForeignCall id fun (c:es) _ _) =
    tracePP "chkAForeignCall" afc $ (chkCond (chkAExpr c)) && all (isForeignArg . chkAExpr) es
chkAForeignCall afc = False

chkAExpr :: AExpr -> AType
chkAExpr e@(APrim _ t PrimMul es) =
        let ts = map chkAExpr es
            -- getBit (ATBit n) = n
            -- getBit _ = internalError("ACheck checkAExpr.getBit" ++ (show e))
        -- multiplication can widen or narrow the result
        in  if all isBit ts && isBit t  -- && sum (map getBit ts) == getBit t
            then
                t
            else
                internalError ("chkAExpr * : " ++ ppReadable e)
-- the quotient has the size of the dividend, the remainder that of the divisor
chkAExpr e@(APrim _ t PrimQuot es) =
        case (t, map chkAExpr es) of
          (ATBit n, [ATBit n1, ATBit _]) | eqASize n n1 -> t
          _ -> internalError ("chkAExpr quot : " ++ ppReadable e)
chkAExpr e@(APrim _ t PrimRem es) =
        case (t, map chkAExpr es) of
          (ATBit n, [ATBit _, ATBit n2]) | eqASize n n2 -> t
          _ -> internalError ("chkAExpr rem : " ++ ppReadable e)
chkAExpr e@(APrim _ t PrimConcat es) =
        let ts = map chkAExpr es
            getBit (ATBit n) = n
            getBit _ = internalError("ACheck checkAExpr.getBit" ++ (show e))
            sumBits = aSizeSum (map getBit ts)
        in  if all isBit ts && isBit t && eqASize sumBits (getBit t)
            then
                t
            else
                if not (isBit t) then internalError ("chkAExpr ++: result not bit type (" ++ ppString t ++ "): " ++ ppReadable e)
                else if not (all isBit ts) then internalError ("chkAExpr ++: some args not bit type (" ++ ppString ts ++ "): " ++ ppReadable e)
                else internalError ("chkAExpr ++: expression bitsize (" ++ ppString (getBit t) ++ ") does not match sum of args bitsizes (" ++ ppString sumBits ++ ") from (" ++ ppString ts ++ "): " ++ ppReadable e)
chkAExpr e@(APrim _ t op es) | isRelOp op =
        let ts = map chkAExpr es
        in  if t == aTBool && all isBit ts && allSameAType ts
                then t
                else internalError ("chkAExpr: relop " ++ ppReadable (e, t, ts))
chkAExpr e@(APrim _ t op [v]) | op == PrimSignExt || op == PrimZeroExt =
        case (chkAExpr v, t) of
        (ATBitC n, ATBitC m) | n <= m -> t
        (ATBit s1, ATBit s2) | not (isConcreteSize s1 && isConcreteSize s2) -> t
        _ -> internalError ("chkAExpr: " ++ ppReadable (e, chkAExpr v, t))
chkAExpr e@(APrim _ t PrimIf (c:es)) =
    if all ((compatTypesWthStr t) . chkAExpr) es && chkAExpr c == aTBool
    then t
    else internalError ("chkAExpr: if " ++ ppReadable (e, t))
chkAExpr e@(APrim _ t op es) | op == PrimPriMux || op == PrimMux =
        if f es
                then t
                else internalError ("chkAExpr: mux " ++ ppReadable t ++ ppReadable e)
  where f [] = True
        f (c:x:xs) = chkAExpr c == aTBool && compatTypesWthStr (chkAExpr x)  t && f xs
        f _ = internalError "chkAExpr mux"
-- XXX could check a little more
chkAExpr e@(APrim _ t PrimCase (x:v:ces)) =
        if compatTypesWthStr (chkAExpr v) t && chk ces
                then t
                else internalError ("chkAExpr: case " ++ ppReadable e)
  where chk [] = True
        chk (c:e:ces) = eqAType (chkAExpr c) te && compatTypesWthStr (chkAExpr e) t && chk ces
        chk _ = False
        te = chkAExpr x


chkAExpr e@(APrim _ t PrimExtract es) =
        if all (isBit . chkAExpr) es
                then t
                else internalError ("chkAExpr: extract " ++ ppReadable e)
chkAExpr e@(APrim _ t op [e1, e2]) | isShift op =
        if eqAType (chkAExpr e1) t {- XXX && chkAExpr e2 == aTNat-}
                then t
                else internalError ("chkAExpr: shift " ++ ppReadable e)

chkAExpr e@(APrim _ arr_ty PrimBuildArray elem_es) =
    case arr_ty of
      ATArray sz elem_ty ->
          if (SizeConst (genericLength elem_es) /= sz)
          then internalError ("chkAExpr: array size: " ++ ppReadable e)
          else if all ((compatTypesWthStr elem_ty) . chkAExpr) elem_es
               then arr_ty
               else internalError ("chkAExpr: array elems: " ++ ppReadable e ++
                                   ppReadable elem_ty ++
                                   ppReadable (map chkAExpr elem_es))
      _ -> internalError ("chkAExpr: array type: " ++ ppReadable (arr_ty, e))
chkAExpr e@(APrim _ ret_ty PrimArrayDynSelect es) =
  let err = internalError ("chkAExpr: array select: " ++ ppReadable e)
  in  case es of
        [arr_e, idx_e] ->
            case (chkAExpr arr_e) of
              (ATArray sz elem_ty) ->
                  if ((compatTypesWthStr ret_ty elem_ty) &&
                      isBit (chkAExpr idx_e))
                  then ret_ty
                  else err
              _ -> err
        _ -> err
chkAExpr e@(APrim _ ret_ty PrimArrayDynUpdate es) =
  -- These should not exist after IExpand
  internalError ("chkAExpr: array update: " ++ ppReadable e)
{-
  let err = internalError ("chkAExpr: array update: " ++ ppReadable e)
  in  case es of
        [arr_e, idx_e, val_e] ->
            case (chkAExpr arr_e) of
              arr_ty@(ATArray sz elem_ty) ->
                  if ((compatTypesWthStr ret_ty arr_ty) &&
                      (compatTypesWthStr elem_ty (chkAExpr val_e)) &&
                      isBit (chkAExpr idx_e))
                  then ret_ty
                  else err
              _ -> err
        _ -> err
-}

chkAExpr e@(APrim _ t PrimStringConcat es)
   | all isStringType (t : map chkAExpr es) = t
   | otherwise = internalError ("chkAExpr: string prim " ++ ppReadable (e, t, map chkAExpr es))

-- all other primitives
chkAExpr e@(APrim _ t op es) =
        if all (eqAType t . chkAExpr) es
                then t
                else internalError ("chkAExpr: other " ++ ppReadable (e, t, map chkAExpr es))

chkAExpr e@(AMethCall t _ _ es) =
        if all chkMethArg es
                then t
                else internalError ("chkAExpr: methcall " ++ ppReadable e)
chkAExpr e@(AFunCall { ae_type = t, ae_args = es }) =
        if all (isForeignArg . chkAExpr) es
                then t
                else internalError ("chkAExpr: funcall " ++ ppReadable e)

chkAExpr (ASInt _ (ATBitC _) (IntLit _ _ i)) | i < 0 =
        internalError ("chkAExpr: negative constant: " ++ show i)
chkAExpr (ASInt _ t@(ATBitC sz) (IntLit _ _ i)) =
        -- check that "log2(i+1) <= sz"
        -- or, in otherwords, "2^sz >  i"
        if (2^sz > i)
        then t
        else internalError ("chkAExpr: integer does not fit in size: " ++
                            ppReadable (i,sz))
chkAExpr (ASInt _ t@(ATBit _) (IntLit _ _ _)) = t
chkAExpr (ASInt _ t (IntLit _ _ i)) =
        internalError ("chkAExpr: non-bit integer: " ++ ppReadable (t,i))

chkAExpr e@(ASClock t c) =
         if chkAClock c
           then t
           else internalError ("chkAExpr: invalid clock: " ++ ppReadable e)

chkAExpr e@(ASReset t r) =
        if chkAReset r
           then t
           else internalError ("chkAExpr: invalid reset: " ++ ppReadable e)

chkAExpr e@(ASInout t r) =
        if chkAInout r
           then t
           else internalError ("chkAExpr: invalid inout: " ++ show e)

chkAExpr e@(AMGate t _ _) =
        if isBit1 t
        then t
        else internalError ("chkAExpr: invalid clock gate: " ++ ppReadable e)

chkAExpr (AGenFor t _ _ kind body lds) =
        let ok = all chkADef lds &&
                 all (\e -> chkAExpr e `seq` True) (genKindExprs kind ++ [body])
        in  if ok then t else internalError "chkAExpr: AGenFor"

chkAExpr e = aType e

chkAClock :: AClock -> Bool
chkAClock (AClock { aclock_osc = osc, aclock_gate = gate }) = isBit1 (aType osc) && isBit1 (aType gate)

chkAReset :: AReset -> Bool
chkAReset (AReset { areset_wire = wire }) = isBit1 (aType wire)

chkAInout :: AInout -> Bool
chkAInout (AInout { ainout_wire = wire }) = isInout_ (aType wire)

isBit :: AType -> Bool
isBit (ATBit _) = True
isBit _ = False

isBit1 :: AType -> Bool
isBit1 (ATBit sz) = (sz == SizeConst 1)
isBit1 _ = False

isString :: AType -> Bool
isString (ATString _) = True
isString _ = False

isReal :: AType -> Bool
isReal (ATReal) = True
isReal _ = False

isClock :: AType -> Bool
isClock t = t == aTClock

isReset :: AType -> Bool
isReset t = t == aTReset

isInout_ :: AType -> Bool
isInout_ (ATAbstract i _) = i == idInout_
isInout_ _ = False

isForeignArg :: AType -> Bool
isForeignArg  e = isBit e || isString e || isReal e
--isBitOrString :: AType -> Bool
--isBitOrString e = isBit e || isString e
isBitOrInout_ :: AType -> Bool
isBitOrInout_ e = isBit e || isInout_ e

-- compare 2 types considering string sizes and algebraic ASize equality
eqAType :: AType -> AType -> Bool
eqAType (ATBit s1) (ATBit s2)               = eqASize s1 s2
eqAType (ATArray n1 t1) (ATArray n2 t2)     = eqASize n1 n2 && eqAType t1 t2
eqAType (ATTuple ts1) (ATTuple ts2)         = length ts1 == length ts2 && and (zipWith eqAType ts1 ts2)
eqAType (ATAbstract i1 ns1) (ATAbstract i2 ns2) =
    i1 == i2 && length ns1 == length ns2 && and (zipWith eqASize ns1 ns2)
eqAType t1 t2                               = t1 == t2

allSameAType :: [AType] -> Bool
allSameAType []     = True
allSameAType (t:ts) = all (eqAType t) ts

compatTypesWthStr :: AType -> AType -> Bool
compatTypesWthStr (ATString ms1) (ATString ms2) = isNothing ms1 || isNothing ms2 || ms1 == ms2
compatTypesWthStr (ATArray sz1 t1) (ATArray sz2 t2) = eqASize sz1 sz2 && compatTypesWthStr t1 t2
compatTypesWthStr t1 t2                         = eqAType t1 t2


isRelOp :: PrimOp -> Bool
isRelOp p = p `elem` [ PrimEQ, PrimULE, PrimULT, PrimSLE, PrimSLT, PrimEQ3 ]

isShift :: PrimOp -> Bool
isShift p = p `elem` [ PrimSL, PrimSRL, PrimSRA ]

tracePP :: Show a => String -> a -> Bool -> Bool
tracePP s x True = True
tracePP s x False = trace ("acheck:" ++ s ++ "\n" ++ show x) False

------
-- Check that the names used in expression are all defined.
--
-- Available names:
--   ps = instantiation parameters
--   is = module inputs (clk, rst, method arguments, imported interface port)
--   ds = defined signals
--   souts = signal names created to attach to submodule ports
-- Expressions:
--   insts = expressions to instantiation
--   ds = expressions defining signals
--   fs = foreign function calls
--
-- Returns any names that are used but not defined.
--
aSignalCheck :: ASPackage -> [AId]
aSignalCheck (ASPackage _ fmod sps ps _ is ios insts souts ds iods fs _ _ _) =
    let
        pnames = sps ++ [ i | (i,_) <- ps ]
        inames = [ i | (i,_) <- is ]
        ionames= [ i | (i,_) <- ios ]
        dnames = [ i | ADef i _ _ _ <- ds ]
        snames = [ i | (i,_) <- souts ]

        -- used in ASDef
        defs = dnames
        -- used in ASPort
        ports = inames ++ snames ++ ionames
        -- used in ASParam
        params = pnames

        -- XXX if parameters carried expressions for their default values,
        -- XXX we would check those uses here

        iexprs = concatMap avi_iargs insts
        dexprs = [ e | ADef i _ e _ <- ds ]
        iodexprs = [ e | ADef i _ e _ <- iods ]
        fexprs = concat [ clks ++ es ++ rsts | (clks, fcalls) <- fs,
                                               AForeignCall _ _ es _ rsts <- fcalls ]

        exprs = fexprs ++ iexprs ++ dexprs ++ iodexprs
        -- build set from the list
        defSet   = S.fromList defs
        portSet  = S.fromList ports
        paramSet = S.fromList params

    in
        checkUses defSet portSet paramSet exprs


-- return The list of all names not referenced in the given environments
checkUses :: S.Set AId -> S.Set AId -> S.Set AId -> [AExpr] -> [AId]
checkUses ds is ps es = concatMap (checkUse ds is ps) es

checkUse :: S.Set AId -> S.Set AId -> S.Set AId -> AExpr -> [AId]
checkUse ds is ps (APrim _ _ _ es)     = checkUses ds is ps es
checkUse ds is ps (AMethCall _ i m es) = checkUses ds is ps es  -- XXX check i and m ?
checkUse ds is ps (AMethValue _ i m)   = [] -- XXX check i and m ?
checkUse ds is ps (ATuple _ es)        = checkUses ds is ps es
checkUse ds is ps (ATupleSel _ e _)    = checkUse ds is ps e
checkUse ds is ps (ANoInlineFunCall _ _ _ es) = checkUses ds is ps es
checkUse ds is ps (AFunCall { ae_args = es }) = checkUses ds is ps es
-- because all of the expressions used are used by the ATaskAction
checkUse ds is ps (ATaskValue { })     = []
checkUse ds is ps (ASPort _ i)         = if (S.member i is) then [] else [i]
checkUse ds is ps (ASParam _ i)        = if (S.member i ps) then [] else [i]
checkUse ds is ps (ASDef _ i)          = if (S.member i ds) then [] else [i]
checkUse ds is ps (ASInt _ _ _)        = []
checkUse ds is ps (ASReal _ _ _)       = []
checkUse ds is ps (ASStr _ _ _)        = []
checkUse ds is ps (ASAny _ Nothing)    = []
checkUse ds is ps (ASAny _ (Just e))   = internalError ("aSignalCheck surviving ASAny: " ++ ppReadable e)
checkUse ds is ps (ASClock _ (AClock { aclock_osc = osc, aclock_gate = gate})) =
                                       (checkUse ds is ps osc) ++ (checkUse ds is ps gate)
checkUse ds is ps (ASReset _ (AReset { areset_wire = wire })) =
                                       checkUse ds is ps wire
checkUse ds is ps (ASInout _ (AInout { ainout_wire = wire })) =
                                       checkUse ds is ps wire
checkUse ds is ps (AMGate _ i c) = []  -- XXX check i and c ?
checkUse ds is ps (AGenFor _ gv _ kind body lds) =
    let ps' = S.union ps (S.fromList (gv : [ av | AGKFold { agk_acc_var = av } <- [kind] ]))
        ds' = S.union ds (S.fromList [ i | ADef i _ _ _ <- lds ])
    in  checkUses ds is ps (genKindExprs kind) ++
        checkUses ds' is ps' (body : [ e | ADef _ _ e _ <- lds ])

------

-- After aState, method calls should all have been converted to port
-- connections to submodules.  AMethCall and AMethValue should not
-- exist in the ASPackage.  Task and foreign function calls can still
-- exist.

-- AMOsc, AMGate, AMReset should also have been converted to port
-- connections.

aSMethCheck :: ASPackage -> Bool
aSMethCheck (ASPackage _ _ _ _ _ _ _ ss _ ds iods fs _ _ _) =
    all chkMethAVInst ss  &&
    all chkMethADef ds    &&
    all chkMethADef iods  &&
    all chkMethAForeignBlock fs


chkMethAExpr :: AExpr -> Bool
chkMethAExpr e@(AMethCall { }) =
    internalError ("chkMethAExpr: methcall " ++ ppReadable e)
chkMethAExpr e@(AMethValue { }) =
    internalError ("chkMethAExpr: methvalue " ++ ppReadable e)
chkMethAExpr e@(AMGate { }) =
    internalError ("chkMethAExpr: mgate " ++ ppReadable e)
chkMethAExpr (APrim _ _ _ es) = all chkMethAExpr es
chkMethAExpr (AFunCall { ae_args = es }) = all chkMethAExpr es
chkMethAExpr (AGenFor _ _ _ kind body lds) =
    all chkMethAExpr (genKindExprs kind ++ [body] ++ [ e | ADef _ _ e _ <- lds ])
chkMethAExpr (ATaskValue { }) = True
-- Others don't have arguments to recurse
chkMethAExpr _ = True

-- Check the expressions in defs
chkMethADef :: ADef -> Bool
chkMethADef (ADef _ _ e _) = chkMethAExpr e

-- Check the expressions in instantiations
chkMethAVInst :: AVInst -> Bool
chkMethAVInst aa =
    all chkMethAExpr (getPorts aa) &&
    all chkMethAExpr (getInouts aa) &&
    all chkMethAExpr (getClocks aa) &&
    all chkMethAExpr (getResets aa)

-- Check the expressions in foreign blocks
chkMethAForeignBlock :: AForeignBlock -> Bool
chkMethAForeignBlock (clks, fcalls) = all chkMethAForeignCall fcalls

chkMethAForeignCall :: AForeignCall -> Bool
chkMethAForeignCall (AForeignCall _ _ es _ rsts) =
    all chkMethAExpr (es ++ rsts)
