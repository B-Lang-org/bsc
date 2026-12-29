{-# LANGUAGE PatternGuards #-}
module ASyntaxUtil where
import ASyntax

import ErrorUtil(internalError)

import qualified Data.Set as S
import qualified Data.Map as M
import Prim
import PPrint
import IntLit
import SCC(tsort)
import Util(separate, makePairs)
import qualified Data.List as L
import Data.Bits(shiftR)
import Data.Functor.Const(Const(..))
import Data.Functor.Identity(Identity(..))
import Data.List(nub, genericIndex, genericDrop)
import Data.Maybe(mapMaybe, fromMaybe, isNothing)
import Id(Id, mkId)
import Position(noPosition)
import FStringCompat(mkFString)
import IType(IType(..))
import Control.Monad(liftM)
import PreIds(idInout_, idTAdd, idTSub, idTMul, idTDiv, idTLog, idTExp, idTMax, idTMin)

-- ---------------

-- Lower a PrimCase / PrimPriMux / PrimMux into nested PrimIf expressions
-- for Verilog-2001 constant-expression contexts (localparam / parameter args)
-- and parameter-only combinational defs (which cannot use always @(param)).
aCaseMuxToIf :: AExpr -> AExpr
aCaseMuxToIf (APrim aid t PrimCase (x : defarm : ces)) =
    let fullcase = case aSize x of { SizeConst n -> (2^n * 2) == length ces; _ -> False }
        go [] = defarm
        go [(_, e)] | fullcase = e
        go ((c, e) : rest) = APrim aid t PrimIf [APrim aid aTBool PrimEQ [x, c], e, go rest]
    in  go (makePairs ces)
aCaseMuxToIf (APrim aid t op es) | op == PrimPriMux || op == PrimMux =
    let go [] = ASAny t Nothing
        go [(_, e)] = e
        go ((c, e) : rest) = APrim aid t PrimIf [c, e, go rest]
    in  go (makePairs es)
aCaseMuxToIf e = e

aAllOnesBase :: AId -> Integer -> ASize -> AExpr
aAllOnesBase aid base (SizeConst w) = ASInt aid (ATBitC w) (IntLit Nothing base (2 ^ w - 1))
aAllOnesBase aid base sz            = ASInt aid (ATBit sz) (IntLit Nothing base (-1))

isCanonicalBitLit :: Integer -> Integer -> Bool
isCanonicalBitLit w v
  | w < 0 || v < 0 = False
  | v == 0         = True
  | w == 0         = False
  | otherwise      = w > toInteger (maxBound :: Int) || shiftR v (fromInteger w) == 0

maskToWidth :: Integer -> Integer -> Integer
maskToWidth w v
  | w <= 0                = 0
  | isCanonicalBitLit w v = v
  | otherwise             = v `mod` (2 ^ w)

mkSizedLit :: AId -> Integer -> Integer -> AExpr
mkSizedLit aid w v = ASInt aid (ATBit (SizeConst w)) (ilSizedDec w (maskToWidth w v))

-- IsLiteral is a class to check if A or AX expressions are integer or string literals or not
-- _ is counted as a literal for convenience
-- isLiteralExp is an expression with only literal arguments
isLiteralExp :: AExpr -> Bool
isLiteralExp x = isLiteral x

isLiteral :: AExpr -> Bool
isLiteral (ASInt {}) = True
isLiteral (ASStr {}) = True
isLiteral (ASAny {}) = True
isLiteral (APrim {ae_args = es}) = all isLiteral es
isLiteral _ = False

-- utility function to check if you have a bare constant
isConst :: AExpr -> Bool
isConst (ASInt _ _ (IntLit {})) = True
isConst (ASAny {}) = True
isConst _ = False

clog2FunName :: String
clog2FunName = "$clog2"

mkClog2AExpr :: AType -> AId -> AExpr -> AExpr
mkClog2AExpr ty cid arg = AFunCall ty cid clog2FunName False [arg]

isClog2AExpr :: AExpr -> Maybe (AType, AExpr)
isClog2AExpr (AFunCall ty _ fn False [arg]) | fn == clog2FunName = Just (ty, arg)
isClog2AExpr _ = Nothing

-- True when e is a Verilog constant expression built strictly from literals
-- and size parameters / genvars / localparams in `spset`.
isConstOrSizeParamExpr :: S.Set AId -> AExpr -> Bool
isConstOrSizeParamExpr spset = go
  where
    go (ASInt _ _ (IntLit {})) = True
    go (ASParam _ i) = S.member i spset
    go (ASDef _ i)   = S.member i spset
    go (AFunCall _ _ fn False es) | fn == clog2FunName = all go es
    go (APrim _ _ op es) = op `notElem` [PrimBuildArray, PrimArrayDynSelect] && all go es
    go _ = False

hasSizeParamExpr :: S.Set AId -> AExpr -> Bool
hasSizeParamExpr spset = go
  where
    go (ASParam _ i) = S.member i spset
    go e             = any go (aExprSubExprs e)

sizeToAExpr :: ASize -> AExpr
sizeToAExpr (ASize t0) = go t0
  where
    bin op a b = APrim defaultAId aTSize op [go a, go b]
    mm isMax a b =
        let (ea, eb) = (go a, go b)
        in  APrim defaultAId aTSize PrimIf
              [APrim defaultAId aTBool PrimULT [ea, eb],
               if isMax then eb else ea, if isMax then ea else eb]
    go (ITNum n) = aSizeNat n
    go (ITVar v) = ASParam aTSize v
    go (ITAp (ITAp (ITCon op _ _) a) b)
        | op == idTAdd = bin PrimAdd a b
        | op == idTSub = bin PrimSub a b
        | op == idTMul = bin PrimMul a b
        -- TDiv#(a, b) is ceiling division: (a + b - 1) / b
        | op == idTDiv =
            let num = aSizeSub (aSizeAdd (ASize a) (ASize b)) (SizeConst 1)
            in  APrim defaultAId aTSize PrimQuot [sizeToAExpr num, go b]
        | op == idTMax = mm True a b
        | op == idTMin = mm False a b
    go (ITAp (ITCon op _ _) a)
        | op == idTLog = mkClog2AExpr aTSize defaultAId (go a)
        | op == idTExp = APrim defaultAId aTSize PrimSL [aSizeNat 1, go a]
    go t = internalError ("ASyntaxUtil.sizeToAExpr: unexpected numeric IType: " ++ ppReadable t)

aExprToSizeExpr :: AExpr -> Maybe ASize
aExprToSizeExpr = aExprToSizeExprCore Nothing

-- Recover a symbolic ASize strictly from a sizeToAExpr expression whose
-- ASParam variables belong to the module's size parameter set `spset` and
-- whose compound operators carry aTSize.
aExprToSizeExprIn :: S.Set AId -> AExpr -> Maybe ASize
aExprToSizeExprIn spset = aExprToSizeExprCore (Just spset)

aExprToSizeExprCore :: Maybe (S.Set AId) -> AExpr -> Maybe ASize
aExprToSizeExprCore mSpset = go
  where
    okTy ty = maybe True (const (ty == aTSize)) mSpset
    isBitTy (ATBit _) = True
    isBitTy _         = False

    go (ASInt _ ty (IntLit _ _ n)) | isNothing mSpset || isBitTy ty = Just (SizeConst n)
    go (ASParam ty v)
      | maybe True (\sp -> ty == aTSize && S.member v sp) mSpset = Just (SizeVar v)
    go (APrim _ ty op (e:es))
      | okTy ty, Just f <- lookup op [(PrimAdd, aSizeAdd), (PrimMul, aSizeMul)] =
          L.foldl' f <$> go e <*> mapM go es
    go (APrim _ ty PrimSub [a, b]) | okTy ty = aSizeSub <$> go a <*> go b
    -- Inverse of sizeToAExpr's ceiling-division encoding:
    -- floor(num / den) = ceil((num + 1 - den) / den)
    go (APrim _ ty PrimQuot [a, b]) | okTy ty =
        (\n d -> aSizeDiv (aSizeSub (aSizeAdd n (SizeConst 1)) d) d) <$> go a <*> go b
    go e | Just (ty, a) <- isClog2AExpr e, okTy ty = aSizeLog2 <$> go a
    go (APrim _ ty PrimSL [a, b]) | okTy ty =
        case (a, b) of
          (ASInt _ _ (IntLit _ _ 1), _)          -> aSizeExp2 <$> go b
          (_, ASInt _ _ (IntLit _ _ k)) | k >= 0 -> (`aSizeMul` SizeConst (2 ^ k)) <$> go a
          _                                      -> Nothing
    go (APrim _ ty PrimIf [cond, et, ef]) | okTy ty =
        let (c, et', ef') = case cond of
                              APrim _ _ PrimBNot [c2] -> (c2, ef, et)
                              c1                      -> (c1, et, ef)
        in  case c of
              APrim _ _ op [ea, eb] | op == PrimULT || op == PrimULE -> do
                (sa, sb, st, sf) <- (,,,) <$> go ea <*> go eb <*> go et' <*> go ef'
                if eqASize st sb && eqASize sf sa then Just (aSizeMax sa sb)
                else if eqASize st sa && eqASize sf sb then Just (aSizeMin sa sb)
                else Nothing
              _ -> Nothing
    go (APrim _ ty PrimZeroExt [a]) | okTy ty = go a
    go _ = Nothing

extractBoundsIn :: S.Set AId -> AExpr -> AExpr -> Maybe (ASize, ASize)
extractBoundsIn spset h l = (,) <$> aExprToSizeExprIn spset h <*> aExprToSizeExprIn spset l

isExactPartSelectIn :: S.Set AId -> AType -> AExpr -> AExpr -> Bool
isExactPartSelectIn spset (ATBit k) h l =
    maybe False (\(hi, lo) -> eqASize k (aSizeAdd (aSizeSub hi lo) (SizeConst 1)))
                (extractBoundsIn spset h l)
isExactPartSelectIn _ _ _ _ = False

aTypeSizes :: AType -> [ASize]
aTypeSizes (ATBit sz)        = [sz]
aTypeSizes (ATString msz)    = maybe [] (: []) msz
aTypeSizes ATReal            = []
aTypeSizes (ATArray len ety) = len : aTypeSizes ety
aTypeSizes (ATTuple tys)     = concatMap aTypeSizes tys
aTypeSizes (ATAbstract _ ns) = ns

isASAny :: AExpr -> Bool
isASAny (ASAny {}) = True
isASAny _          = False

is_aidef :: AIFace -> Bool
is_aidef (AIDef {}) = True
is_aidef _ = False

is_aiaction :: AIFace -> Bool
is_aiaction (AIAction {}) = True
is_aiaction _ = False

isInoutType :: AType -> Bool
isInoutType (ATAbstract i _) = i == idInout_
isInoutType _ = False

-- ---------------

-- aVars is a class that tells you the variables used by a "thing"
class AVars a where
    aVars :: a -> [AId]
    aVars _ = []

instance (AVars a, AVars b) => AVars (a, b) where
    aVars (a, b) = aVars a ++ aVars b

instance AVars AExpr where
    aVars (ASDef _ i) = [i]
    aVars (ASPort _ i) = [i]
    aVars (ASParam _ i) = [i]
    aVars (APrim _ _ _ es) = concatMap aVars es
    aVars (ANoInlineFunCall _ _ _ es) = concatMap aVars es
    aVars (AFunCall _ _ _ _ es) = concatMap aVars es
    aVars (AMethCall _ _ _ es) = concatMap aVars es
    aVars (ATuple _ es) = concatMap aVars es
    aVars (ATupleSel _ e _) = aVars e
    aVars (AGenFor _ gv _ kind body lds) =
        let accIds = case kind of { AGKFold { agk_acc_var = av } -> [av]; _ -> [] }
            bound  = S.fromList (gv : accIds ++ [ i | ADef i _ _ _ <- lds ])
            initVs = case kind of
                       AGKFold { agk_init = mi, agk_base = mb } ->
                           maybe [] aVars mi ++ maybe [] aVars mb
                       _ -> []
            bodyVs = filter (`S.notMember` bound) (aVars body ++ concatMap aVars lds)
        in  initVs ++ bodyVs
--  aVars (ATaskValue ...) = [] -- because the variables are really "used"
-- by the action which sets it
-- same for AMethValue
    aVars _ = []


instance AVars AAction where
    aVars aa = concatMap aVars (aact_args aa)


instance AVars AForeignCall where
    aVars afc = concatMap aVars (afc_args afc)
                        ++ concatMap aVars (afc_resets afc)

instance AVars AIFace where
    aVars (AIDef _ _ _ p d _ asmps) = aVars p ++ aVars d ++ aVars asmps
    aVars (AIAction _ _ p _ rs _) = aVars p ++ aVars rs
    aVars (AIActionValue _ _ p _ rs d _) = aVars p ++ aVars rs ++ aVars d

    -- XXX wire variables?
    aVars _ = []

instance AVars ARule where
    aVars (ARule _ _ _ _ p as asmps _) = aVars p ++ concatMap aVars as ++ concatMap aVars asmps

instance AVars AAssumption where
    aVars (AAssumption p as) = aVars p ++ concatMap aVars as

instance (AVars a) => AVars [a] where
    aVars xs = concatMap aVars xs

instance AVars ADef where
    aVars (ADef _ _ e _) = aVars e

instance AVars AVInst where
    aVars inst = aVars (avi_iargs inst)


-- ---------------

-- find AMethValue uses in an AExpr
aMethValues :: AExpr -> [(AId, AId, AType)]
aMethValues e@(APrim {}) = concatMap aMethValues (ae_args e)
aMethValues e@(AMethCall {}) = concatMap aMethValues (ae_args e)
aMethValues (AMethValue ty obj meth) = [(obj,meth,ty)]
aMethValues (ATuple _ es) = concatMap aMethValues es
aMethValues (ATupleSel _ e _) = aMethValues e
aMethValues e@(ANoInlineFunCall {}) = concatMap aMethValues (ae_args e)
aMethValues e@(AFunCall {}) = concatMap aMethValues (ae_args e)
aMethValues (ATaskValue {}) = []
aMethValues (ASPort {}) = []
aMethValues (ASParam {}) = []
aMethValues (ASDef {}) = []
aMethValues (ASInt {}) = []
aMethValues (ASReal {}) = []
aMethValues (ASStr {}) = []
aMethValues (ASAny {}) = []
aMethValues (ASClock {}) = []
aMethValues (ASReset {}) = []
aMethValues (ASInout {}) = []
aMethValues (AMGate {}) = []
aMethValues (AGenFor _ _ _ kind body lds) =
    concatMap aMethValues (genKindExprs kind ++ [body] ++ map adef_expr lds)

-- find AMethCall uses in an AExpr (ignore references to AV values)
aMethCalls :: AExpr -> [(AId, AId)]
aMethCalls e@(APrim {}) = concatMap aMethCalls (ae_args e)
aMethCalls (AMethCall _ obj meth es) = ((obj,meth) : concatMap aMethCalls es)
aMethCalls (AMethValue _ obj meth) = []
aMethCalls (ATuple _ es) = concatMap aMethCalls es
aMethCalls (ATupleSel _ e _) = aMethCalls e
aMethCalls e@(ANoInlineFunCall {}) = concatMap aMethCalls (ae_args e)
aMethCalls e@(AFunCall {}) = concatMap aMethCalls (ae_args e)
aMethCalls (ATaskValue {}) = []
aMethCalls (ASPort {}) = []
aMethCalls (ASParam {}) = []
aMethCalls (ASDef {}) = []
aMethCalls (ASInt {}) = []
aMethCalls (ASReal {}) = []
aMethCalls (ASStr {}) = []
aMethCalls (ASAny {}) = []
aMethCalls (ASClock {}) = []
aMethCalls (ASReset {}) = []
aMethCalls (ASInout {}) = []
aMethCalls (AMGate {}) = []
aMethCalls (AGenFor _ _ _ kind body lds) =
    concatMap aMethCalls (genKindExprs kind ++ [body] ++ map adef_expr lds)

-- find ATaskValue uses in an AExpr
aTaskValues :: AExpr -> [(AId, Integer, AType)]
aTaskValues e@(APrim {}) = concatMap aTaskValues (ae_args e)
aTaskValues e@(AMethCall {}) = concatMap aTaskValues (ae_args e)
aTaskValues (AMethValue {}) = []
aTaskValues (ATuple _ es) = concatMap aTaskValues es
aTaskValues (ATupleSel _ e _) = aTaskValues e
aTaskValues e@(ANoInlineFunCall {}) = concatMap aTaskValues (ae_args e)
aTaskValues e@(AFunCall {}) = concatMap aTaskValues (ae_args e)
aTaskValues (ATaskValue ty f_id fun isC cookie) = [(f_id, cookie, ty)]
aTaskValues (ASPort {}) = []
aTaskValues (ASParam {}) = []
aTaskValues (ASDef {}) = []
aTaskValues (ASInt {}) = []
aTaskValues (ASReal {}) = []
aTaskValues (ASStr {}) = []
aTaskValues (ASAny {}) = []
aTaskValues (ASClock {}) = []
aTaskValues (ASReset {}) = []
aTaskValues (ASInout {}) = []
aTaskValues (AMGate {}) = []
aTaskValues (AGenFor _ _ _ kind body lds) =
    concatMap aTaskValues (genKindExprs kind ++ [body] ++ map adef_expr lds)

-- find calls to foreign functions in an AExpr
exprForeignCalls :: AExpr -> [AExpr]
exprForeignCalls e@(AFunCall {})  =
  if (ae_isC e)
  then e : concatMap exprForeignCalls (ae_args e)
  else (concatMap exprForeignCalls (ae_args e))
exprForeignCalls e@(APrim {})     = concatMap exprForeignCalls (ae_args e)
exprForeignCalls e@(AMethCall {}) = concatMap exprForeignCalls (ae_args e)
exprForeignCalls (ATuple _ es) = concatMap exprForeignCalls es
exprForeignCalls (ATupleSel _ e _) = exprForeignCalls e
exprForeignCalls e@(ANoInlineFunCall {}) =
  concatMap exprForeignCalls (ae_args e)
exprForeignCalls (AGenFor _ _ _ kind body lds) =
  concatMap exprForeignCalls (genKindExprs kind ++ [body] ++ map adef_expr lds)
exprForeignCalls _                  = []

genKindExprs :: AGenKind -> [AExpr]
genKindExprs (AGKPack {}) = []
genKindExprs (AGKFold { agk_init = mi, agk_base = mb }) =
    maybe [] (:[]) mi ++ maybe [] (:[]) mb

-- Alpha-canonicalize bound genvars, fold accumulators, and loop-local def ids
-- inside AGenFor so structurally identical generate-for blocks CSE together.
canonGenForKey :: AExpr -> AExpr
canonGenForKey gf@(AGenFor {}) = go (0 :: Int) M.empty gf
  where
    -- The canonical names start with a space, which no identifier of a
    -- design or of the compiler has, so a free variable of the block (for
    -- example a module parameter that is named _cgv_0) cannot be taken for a
    -- bound one.
    mkCid s = mkId noPosition (mkFString (' ' : s))
    go d ren (AGenFor ty gv len kind body lds) =
        let gv'  = mkCid ("_cgv_" ++ show d)
            ren1 = M.insert gv (ASParam (ATBit (SizeConst 64)) gv') ren
            (kind', ren2) = case kind of
              AGKPack {} -> (kind, ren1)
              AGKFold av aw ir isc mi mb ->
                  let av' = mkCid ("_cacc_" ++ show d)
                  in  (AGKFold av' aw ir isc (fmap (go d ren) mi) (fmap (go d ren) mb),
                       M.insert av (ASParam (ATBit aw) av') ren1)
            step (m, revDs, k) (ADef i dt de ps) =
                let i'  = mkCid ("_cld_" ++ show d ++ "_" ++ show k)
                    de' = go (d + 1) m de
                in  (M.insert i (ASDef dt i') m, ADef i' dt de' ps : revDs, k + (1 :: Int))
            (ren3, revLds', _) = L.foldl' step (ren2, [], 0) (tsortADefs lds)
        in  AGenFor ty gv' len kind' (go (d + 1) ren3 body) (reverse revLds')
    go _ ren (ASParam t i) = case M.lookup i ren of
                               Just (ASParam _ i') -> ASParam t i'
                               Just e'             -> e'
                               Nothing             -> ASParam t i
    go _ ren (ASDef t i)   = M.findWithDefault (ASDef t i) i ren
    go d ren (APrim _ t op es) = APrim defaultAId t op (map (go d ren) es)
    go _ _   (ASInt _ t il)    = ASInt defaultAId t il
    go d ren e                 = mapAExprChildren (go d ren) e
canonGenForKey e = e

bfsReach :: Ord a => (a -> [a]) -> [a] -> S.Set a
bfsReach nexts seeds = go S.empty seeds
  where
    go vis [] = vis
    go vis (x:xs)
      | S.member x vis = go vis xs
      | otherwise      = go (S.insert x vis) (nexts x ++ xs)

-- find calls to foreign functions in an AAction
actionForeignCalls :: AAction -> [Either AAction AExpr]
actionForeignCalls a@(AFCall {}) =
  if (afcall_isC a)
  then Left a : map Right (concatMap exprForeignCalls (aact_args a))
  else map Right (concatMap exprForeignCalls (aact_args a))
actionForeignCalls a@(ATaskAction {}) =
  if (ataskact_isC a)
  then Left a : map Right (concatMap exprForeignCalls (aact_args a))
  else map Right (concatMap exprForeignCalls (aact_args a))
actionForeignCalls a@(ACall {})  =
  map Right (concatMap exprForeignCalls (aact_args a))

getForeignCallNames :: APackage -> [String]
getForeignCallNames apkg =
  let ffunc_expr_uses    = nub $ findAExprs exprForeignCalls apkg
      ffunc_expr_names   =
        [ i | (AFunCall { ae_funname = i, ae_isC = True }) <- ffunc_expr_uses ]
      ifc_rules          = concatMap aIfaceRules (apkg_interface apkg)
      ffunc_action_uses  = concatMap arule_actions
                                     ((apkg_rules apkg) ++ ifc_rules)
      -- this returns action and expr uses, so take just the fst
      calls              = concatMap actionForeignCalls ffunc_action_uses
      ffunc_actions      = nub $ fst $ separate calls
      ffunc_action_names =
        let getName (AFCall { afcall_fun = i, afcall_isC = True }) = Just i
            getName (ATaskAction { ataskact_fun = i, ataskact_isC = True }) = Just i
            getName _ = Nothing
        in mapMaybe getName ffunc_actions
  in nub (ffunc_expr_names ++ ffunc_action_names)

-- ---------------

-- extract the type and sizes of ASyntax expressions
class ATypeC a where
    aType :: a -> AType
    aSize :: a -> ASize
    aSize e = aSize (aType e)

aSizeC :: (ATypeC a) => String -> a -> Integer
aSizeC ctx = aSizeConcrete ctx . aSize

instance ATypeC AType where
    aSize e =
        case aType e of
        ATBit s -> s
        ATTuple ts -> aSizeSum (map aSize ts)
        ATString (Just s) -> aSizeMul (SizeConst 8) s   -- 8 bits per character
        ATAbstract i [n] | i==idInout_ -> n
        ATArray sz t -> aSizeMul sz (aSize t)
        ATReal -> SizeConst 64
        t -> internalError ("aSize: " ++ (ppReadable t))
    aType t = t

instance ATypeC AExpr where
    aType e = ae_type e
    aSize e = aSize (ae_type e)

instance ATypeC ADef where
    aType d = adef_type d
    aSize d = aSize $ adef_type d

-- Whether an AType occupies zero hardware bits (0-bit vector, 0-bit abstract
-- type such as Inout#(Bit#(0)), or a tuple whose elements are all zero-width).
-- Unlike aSize, this is total on unsized types like ATString Nothing.
isZeroSizedAType :: AType -> Bool
isZeroSizedAType (ATBit n)                       = n == SizeConst 0
isZeroSizedAType (ATTuple ts)                    = all isZeroSizedAType ts
isZeroSizedAType (ATAbstract { ata_sizes = [n]}) = n == SizeConst 0
isZeroSizedAType _                               = False

isNonZeroSizedAType :: AType -> Bool
isNonZeroSizedAType = not . isZeroSizedAType

-- The bit range [hi:lo] occupied by element `idx` (1-based) of a tuple type,
-- whose elements are laid out with the first in the most-significant position.
-- Shared by the Verilog (ATupleSel -> bit-slice) and Bluesim (ATupleSel ->
-- extract) lowerings so they stay in sync.
tupleElemRange :: AType -> Integer -> (Integer, Integer)
tupleElemRange (ATTuple ts) idx =
    let sizes = map (aSizeC "ASyntaxUtil.tupleElemRange") ts
        lo    = sum (genericDrop idx sizes)          -- bits below the element
        hi    = lo + (sizes `genericIndex` (idx - 1)) - 1
    in  (hi, lo)
tupleElemRange t _ =
    internalError ("tupleElemRange: not a tuple type: " ++ ppReadable t)


-- ---------------

-- Return the AExprs that drive the input ports for a method argument.
argInputPorts :: AExpr -> [AExpr]
argInputPorts (ATuple _ es) = es
argInputPorts e = case aType e of
  ATTuple ts -> [ ATupleSel t e idx | (idx, t) <- zip [1..] ts ]
  _          -> [e]

-- ---------------

class ATypes a where
    traverseATypes :: Applicative f => (AType -> f AType) -> a -> f a
    mapATypes :: (AType -> AType) -> a -> a
    mapATypes f = runIdentity . traverseATypes (Identity . f)
    findATypes :: (AType -> [b]) -> a -> [b]
    findATypes f = getConst . traverseATypes (Const . f)

instance ATypes AType where traverseATypes = id
instance ATypes a => ATypes [a] where traverseATypes = traverse . traverseATypes
instance ATypes a => ATypes (Maybe a) where traverseATypes = traverse . traverseATypes

instance ATypes AAbstractInput where
    traverseATypes f (AAI_Port (i, t)) = (\t' -> AAI_Port (i, t')) <$> f t
    traverseATypes _ ai                = pure ai

instance ATypes ADef where
    traverseATypes f (ADef i t e p) = (\t' -> ADef i t' e p) <$> f t

instance ATypes AAction where
    traverseATypes f a@(ATaskAction { ataskact_value_type = t }) =
        (\t' -> a { ataskact_value_type = t' }) <$> f t
    traverseATypes _ a = pure a

instance ATypes AAssumption where
    traverseATypes f (AAssumption p acts) = AAssumption p <$> traverseATypes f acts

instance ATypes ARule where
    traverseATypes f r =
        (\as ps -> r { arule_actions = as, arule_assumps = ps })
        <$> traverseATypes f (arule_actions r) <*> traverseATypes f (arule_assumps r)

instance ATypes AIFace where
    traverseATypes f ifc =
        let trIns = traverse (traverse (\(i, t) -> (,) i <$> f t))
        in  case ifc of
              AIDef {} -> (\ins v ps -> ifc { aif_inputs = ins, aif_value = v, aif_assumps = ps })
                          <$> trIns (aif_inputs ifc)
                          <*> traverseATypes f (aif_value ifc)
                          <*> traverseATypes f (aif_assumps ifc)
              AIAction {} -> (\ins b -> ifc { aif_inputs = ins, aif_body = b })
                             <$> trIns (aif_inputs ifc)
                             <*> traverseATypes f (aif_body ifc)
              AIActionValue {} -> (\ins b v -> ifc { aif_inputs = ins, aif_body = b, aif_value = v })
                                  <$> trIns (aif_inputs ifc)
                                  <*> traverseATypes f (aif_body ifc)
                                  <*> traverseATypes f (aif_value ifc)
              _ -> pure ifc

instance ATypes AVInst where
    traverseATypes f avi =
        let trMT (ins, men, outs) =
                (,,) <$> traverse (traverse f) ins <*> traverse f men <*> traverse f outs
        in  (\t mts -> avi { avi_type = t, avi_meth_types = mts })
            <$> f (avi_type avi) <*> traverse trMT (avi_meth_types avi)

instance ATypes APackage where
    traverseATypes f p =
        (\is sis lds rs ifcs ->
           p { apkg_inputs = is, apkg_state_instances = sis, apkg_local_defs = lds,
               apkg_rules = rs, apkg_interface = ifcs })
        <$> traverseATypes f (apkg_inputs p)
        <*> traverseATypes f (apkg_state_instances p)
        <*> traverseATypes f (apkg_local_defs p)
        <*> traverseATypes f (apkg_rules p)
        <*> traverseATypes f (apkg_interface p)

substATypeSizes :: M.Map String Integer -> AType -> AType
substATypeSizes env = go
  where
    sub = substASizeByName env
    go (ATBit sz)         = ATBit (sub sz)
    go (ATString msz)     = ATString (fmap sub msz)
    go ATReal             = ATReal
    go (ATArray len ety)  = ATArray (sub len) (go ety)
    go (ATTuple tys)      = ATTuple (map go tys)
    go (ATAbstract i szs) = ATAbstract i (map sub szs)

aExprSubExprs :: AExpr -> [AExpr]
aExprSubExprs (APrim _ _ _ es)            = es
aExprSubExprs (AMethCall _ _ _ es)        = es
aExprSubExprs (ATuple _ es)               = es
aExprSubExprs (ATupleSel _ e _)           = [e]
aExprSubExprs (ANoInlineFunCall _ _ _ es) = es
aExprSubExprs (AFunCall _ _ _ _ es)       = es
aExprSubExprs (ASAny _ (Just v))          = [v]
aExprSubExprs (ASClock _ (AClock o g))    = [o, g]
aExprSubExprs (ASReset _ (AReset w))      = [w]
aExprSubExprs (ASInout _ (AInout w))      = [w]
aExprSubExprs (AGenFor _ _ _ kind body lds) =
    genKindExprs kind ++ [body] ++ map adef_expr lds
aExprSubExprs _                           = []

traverseAExprChildren :: Applicative f => (AExpr -> f AExpr) -> AExpr -> f AExpr
traverseAExprChildren f = go
  where
    go (APrim i t o es)             = APrim i t o <$> traverse f es
    go (AMethCall t i m es)         = AMethCall t i m <$> traverse f es
    go (ATuple t es)                = ATuple t <$> traverse f es
    go (ATupleSel t e idx)          = (\e' -> ATupleSel t e' idx) <$> f e
    go (ANoInlineFunCall t i fn es) = ANoInlineFunCall t i fn <$> traverse f es
    go (AFunCall t i fn isC es)     = AFunCall t i fn isC <$> traverse f es
    go (ASAny t mv)                 = ASAny t <$> traverse f mv
    go (ASClock t (AClock o g))     = (\o' g' -> ASClock t (AClock o' g')) <$> f o <*> f g
    go (ASReset t (AReset w))       = (ASReset t . AReset) <$> f w
    go (ASInout t (AInout w))       = (ASInout t . AInout) <$> f w
    go (AGenFor t gv len kind body lds) =
        (\kind' body' lds' -> AGenFor t gv len kind' body' lds')
        <$> goKind kind <*> f body <*> traverse (\(ADef i dt de ps) -> (\de' -> ADef i dt de' ps) <$> f de) lds
      where
        goKind k@(AGKPack {}) = pure k
        goKind k@(AGKFold { agk_init = mi, agk_base = mb }) =
            (\mi' mb' -> k { agk_init = mi', agk_base = mb' }) <$> traverse f mi <*> traverse f mb
    go e                            = pure e

mapAExprChildren :: (AExpr -> AExpr) -> AExpr -> AExpr
mapAExprChildren f = runIdentity . traverseAExprChildren (Identity . f)

-- ---------------

class AExprs a where
    mapAExprs :: (AExpr -> AExpr) -> a -> a
    mapMAExprs :: (Monad m) => (AExpr -> m AExpr) -> a -> m a
    findAExprs :: (AExpr -> [b]) -> a -> [b]

instance (AExprs a, AExprs b) => AExprs (a, b) where
    mapAExprs f (a, b) = (mapAExprs f a, mapAExprs f b)
    -- monadic
    mapMAExprs f (a, b) = do a' <- mapMAExprs f a
                             b' <- mapMAExprs f b
                             return (a', b')
    -- find
    findAExprs f (a, b) = findAExprs f a ++ findAExprs f b

instance AExprs AExpr where
    mapAExprs f = f
    -- monadic
    mapMAExprs f = f
    -- find
    findAExprs f = f

instance (AExprs b) => AExprs [b] where
    mapAExprs f l = map (mapAExprs f) l
    -- monadic
    mapMAExprs f l = mapM (mapMAExprs f) l
    -- find
    findAExprs f l = concatMap (findAExprs f) l

instance AExprs AAction where
    mapAExprs f (ACall id mid es) =
        (ACall id mid (mapAExprs f es))
    mapAExprs f (AFCall id fun isC es isA) =
        (AFCall id fun isC (mapAExprs f es) isA)
    mapAExprs f (ATaskAction id fun isC n es tid tty isA) =
        (ATaskAction id fun isC n (mapAExprs f es) tid tty isA)
    -- monadic
    mapMAExprs f (ACall id mid es) =
        do es' <- mapMAExprs f es
           return (ACall id mid es')
    mapMAExprs f (AFCall id fun isC es isA) =
        do es' <- mapMAExprs f es
           return (AFCall id fun isC es' isA)
    mapMAExprs f (ATaskAction id fun isC n es tid tty isA) =
        do es' <- mapMAExprs f es
           return (ATaskAction id fun isC n es' tid tty isA)
    -- find
    findAExprs f (ACall id mid es) = findAExprs f es
    findAExprs f (AFCall id fun isC es isA) = findAExprs f es
    findAExprs f (ATaskAction id fun isC n es tid tty isA) = findAExprs f es

instance AExprs ADef where
    mapAExprs f (ADef id ty e p) = (ADef id ty (mapAExprs f e) p)
    -- monadic
    mapMAExprs f (ADef id ty e p) = do e' <- mapMAExprs f e
                                       return (ADef id ty e' p)
    -- find
    findAExprs f (ADef _ _ e _) = findAExprs f e

instance AExprs AForeignCall where
    -- XXX resets?
    mapAExprs f (AForeignCall id fun es ids resets) =
        (AForeignCall id fun (mapAExprs f es) ids (mapAExprs f resets))
    -- monadic
    mapMAExprs f (AForeignCall id fun es ids resets) =
        do es' <- mapMAExprs f es
           resets' <- mapMAExprs f resets
           return (AForeignCall id fun es' ids resets')
    -- find
    findAExprs f (AForeignCall _ _ es _ resets) =
        findAExprs f es ++ findAExprs f resets

instance AExprs ARule where
    mapAExprs f (ARule rid rps d wp p as asmps splitorig) =
        ARule rid rps d wp (mapAExprs f p) (mapAExprs f as) (mapAExprs f asmps) splitorig
    -- monadic
    mapMAExprs f (ARule rid rps d wp p as asmps splitorig) =
        do p' <- mapMAExprs f p
           as' <- mapMAExprs f as
           asmps' <- mapMAExprs f asmps
           return (ARule rid rps d wp p' as' asmps' splitorig)
    -- find
    findAExprs f (ARule _ _ _ _ p as asmps _) = findAExprs f p ++ findAExprs f as ++ findAExprs f asmps

instance AExprs AAssumption where
   mapAExprs f (AAssumption p as) = AAssumption (mapAExprs f p) (mapAExprs f as)
   mapMAExprs f (AAssumption p as) = do
      p' <- mapMAExprs f p
      as' <- mapMAExprs f as
      return (AAssumption p' as')
   findAExprs f (AAssumption p as) = findAExprs f p ++ findAExprs f as

instance AExprs AIFace where
    mapAExprs f (AIDef mid is wp p def fi asmps) =
        AIDef mid is wp (mapAExprs f p) (mapAExprs f def) fi (mapAExprs f asmps)
    mapAExprs f (AIAction is wp p id rs fi) =
        AIAction is wp (mapAExprs f p) id (mapAExprs f rs) fi
    mapAExprs f (AIActionValue is wp p id rs def fi) =
        AIActionValue is wp (mapAExprs f p) id (mapAExprs f rs) (mapAExprs f def) fi
    mapAExprs f c@(AIClock { }) = c
    mapAExprs f r@(AIReset { }) = r
    mapAExprs f r@(AIInout { }) = r
    -- monadic
    mapMAExprs f (AIDef mid is wp p def fi asmps) =
        do p' <- mapMAExprs f p
           def' <- mapMAExprs f def
           asmps' <- mapMAExprs f asmps
           return (AIDef mid is wp p' def' fi asmps')
    mapMAExprs f (AIAction is wp p id rs fi) =
        do p' <- mapMAExprs f p
           rs' <- mapMAExprs f rs
           return (AIAction is wp p' id rs' fi)
    mapMAExprs f (AIActionValue is wp p id rs def fi) =
        do p' <- mapMAExprs f p
           rs' <- mapMAExprs f rs
           def' <- mapMAExprs f def
           return (AIActionValue is wp p' id rs' def' fi)
    mapMAExprs f c@(AIClock { }) = return c
    mapMAExprs f r@(AIReset { }) = return r
    mapMAExprs f r@(AIInout { }) = return r
    -- find
    findAExprs f (AIDef mid is wp p def fi asmps) =
        findAExprs f p ++ findAExprs f def ++ findAExprs f asmps
    findAExprs f (AIAction is wp p id rs fi) =
        findAExprs f p ++ findAExprs f rs
    findAExprs f (AIActionValue is wp p id rs def fi) =
        findAExprs f p ++ findAExprs f rs ++ findAExprs f def
    findAExprs f c@(AIClock { }) = []
    findAExprs f r@(AIReset { }) = []
    findAExprs f r@(AIInout { }) = []

instance AExprs AVInst where
    mapAExprs f inst = inst { avi_iargs = (mapAExprs f (avi_iargs inst)) }
    -- monadic
    mapMAExprs f inst = do iargs' <- mapMAExprs f (avi_iargs inst)
                           return (inst { avi_iargs = iargs' })
    -- find
    findAExprs f inst = findAExprs f (avi_iargs inst)

instance AExprs ASPackage where
    mapAExprs f pkg@(ASPackage { aspkg_state_instances = vs,
                                aspkg_values = defs,
                                aspkg_inout_values = iodefs,
                                aspkg_foreign_calls = fs })
        = pkg { aspkg_state_instances = (mapAExprs f vs),
                aspkg_values = (mapAExprs f defs),
                aspkg_inout_values = (mapAExprs f iodefs),
                aspkg_foreign_calls = (mapAExprs f fs) }
    -- monadic
    mapMAExprs f pkg@(ASPackage { aspkg_state_instances = vs,
                                  aspkg_values = defs,
                                  aspkg_inout_values = iodefs,
                                  aspkg_foreign_calls = fs })
        = do vs' <- mapMAExprs f vs
             defs' <- mapMAExprs f defs
             iodefs' <- mapMAExprs f iodefs
             fs' <- mapMAExprs f fs
             return (pkg { aspkg_state_instances = vs',
                           aspkg_values = defs',
                           aspkg_inout_values = iodefs',
                           aspkg_foreign_calls = fs' })
    -- find
    findAExprs f pkg@(ASPackage { aspkg_state_instances = vs,
                                aspkg_values = defs,
                                aspkg_inout_values = iodefs,
                                aspkg_foreign_calls = fs })
        = findAExprs f vs ++ findAExprs f defs ++
          findAExprs f iodefs ++ findAExprs f fs

instance AExprs APackage where
    mapAExprs f pack = pack {
        apkg_interface = mapAExprs f (apkg_interface pack),
        apkg_rules = mapAExprs f (apkg_rules pack),
        apkg_state_instances = mapAExprs f (apkg_state_instances pack),
        apkg_local_defs = mapAExprs f (apkg_local_defs pack) }
    -- monadic
    mapMAExprs f pack@(APackage { apkg_interface = ifc,
                                  apkg_rules = rs,
                                  apkg_state_instances = insts,
                                  apkg_local_defs = defs })
        = do ifc' <- mapMAExprs f ifc
             rs' <- mapMAExprs f rs
             insts' <- mapMAExprs f insts
             defs' <- mapMAExprs f defs
             return (pack { apkg_interface = ifc',
                            apkg_rules = rs',
                            apkg_state_instances = insts',
                            apkg_local_defs = defs' })
    -- find
    findAExprs f pack =
        findAExprs f (apkg_interface pack) ++
        findAExprs f (apkg_rules pack) ++
        findAExprs f (apkg_state_instances pack) ++
        findAExprs f (apkg_local_defs pack)


-- ---------------

-- substitute into b using a map from AIds to AExprs
-- defined in terms of mapAExprs

type EMap a = M.Map AId a

aSubst :: (AExprs a) => EMap AExpr -> a -> a
aSubst m = mapAExprs xsub
  where xsub :: AExpr -> AExpr
        xsub x@(ASPort _ i) = M.findWithDefault x i m
        xsub x@(ASParam _ i) = M.findWithDefault x i m
        xsub x@(ASDef _ i) = M.findWithDefault x i m
        xsub (APrim aid t p es) = APrim aid t p (aSubst m es)
        xsub (AMethCall t i meth es) = AMethCall t i meth (aSubst m es)
        xsub (ATuple t es) = ATuple t (aSubst m es)
        xsub (ATupleSel t e n) = ATupleSel t (aSubst m e) n
        xsub (ANoInlineFunCall t i f es) = ANoInlineFunCall t i f (aSubst m es)
        xsub (AFunCall t i f isC es) = AFunCall t i f isC (aSubst m es)
        xsub (ASAny t me) = ASAny t (fmap (aSubst m) me)
        xsub (AGenFor t gv len kind body lds) =
            let accIds = case kind of { AGKFold { agk_acc_var = av } -> [av]; _ -> [] }
                mInner = foldr M.delete m (gv : accIds ++ [ i | ADef i _ _ _ <- lds ])
                kind' = case kind of
                          AGKPack {} -> kind
                          AGKFold { agk_init = mi, agk_base = mb } ->
                              kind { agk_init = fmap (aSubst m) mi, agk_base = fmap (aSubst m) mb }
            in  AGenFor t gv len kind' (aSubst mInner body) (map (aSubst mInner) lds)
        xsub x = x


-- ---------------
-- recursive expression mapping

exprMap :: (AExpr -> Maybe AExpr) -> AExpr -> AExpr
exprMap f e@(ASAny t (Just v)) =
  let e' = ASAny t (Just ((exprMap f) v))
  in fromMaybe e' (f e)
exprMap f e@(APrim i t o args) =
  let e' = APrim i t o (map (exprMap f) args)
  in fromMaybe e' (f e)
exprMap f e@(AMethCall t i m args) =
  let e' = AMethCall t i m (map (exprMap f) args)
  in fromMaybe e' (f e)
exprMap f e@(ATuple t args) =
  let e' = ATuple t (map (exprMap f) args)
  in fromMaybe e' (f e)
exprMap f e@(ATupleSel t expr n) =
  let e' = ATupleSel t (exprMap f expr) n
  in fromMaybe e' (f e)
exprMap f e@(ANoInlineFunCall t i fun args) =
  let e' = ANoInlineFunCall t i fun (map (exprMap f) args)
  in fromMaybe e' (f e)
exprMap f e@(AFunCall t i fun isC args) =
  let e' = AFunCall t i fun isC (map (exprMap f) args)
  in fromMaybe e' (f e)
exprMap f e@(AGenFor t gv len kind body lds) =
  let kind' = case kind of
                AGKPack {} -> kind
                AGKFold { agk_init = mi, agk_base = mb } ->
                    kind { agk_init = fmap (exprMap f) mi, agk_base = fmap (exprMap f) mb }
      lds' = [ ADef i dt (exprMap f de) ps | ADef i dt de ps <- lds ]
      e' = AGenFor t gv len kind' (exprMap f body) lds'
  in fromMaybe e' (f e)
exprMap f e = fromMaybe e (f e)

exprMapM :: (Monad m) => (AExpr -> m (Maybe AExpr)) -> AExpr -> m AExpr
exprMapM f e@(ASAny t (Just v)) = do
  me <- f e
  case me of
    Just e' -> return e'
    Nothing -> do v' <- (exprMapM f) v
                  return $ ASAny t (Just v')
exprMapM f e@(APrim i t o args) = do
  me <- f e
  case me of
    Just e' -> return e'
    Nothing -> do args' <- mapM (exprMapM f) args
                  return $ APrim i t o args'
exprMapM f e@(AMethCall t i m args) = do
  me <- f e
  case me of
    Just e' -> return e'
    Nothing -> do args' <- mapM (exprMapM f) args
                  return $ AMethCall t i m args'
exprMapM f e@(ATuple t elems) = do
  me <- f e
  case me of
    Just e' -> return e'
    Nothing -> do elems' <- mapM (exprMapM f) elems
                  return $ ATuple t elems'
exprMapM f e@(ATupleSel t expr n) = do
  me <- f e
  case me of
    Just e' -> return e'
    Nothing -> do expr' <- exprMapM f expr
                  return $ ATupleSel t expr' n
exprMapM f e@(ANoInlineFunCall t i fun args) = do
  me <- f e
  case me of
    Just e' -> return e'
    Nothing -> do args' <- mapM (exprMapM f) args
                  return $ ANoInlineFunCall t i fun args'
exprMapM f e@(AFunCall t i fun isC args) = do
  me <- f e
  case me of
    Just e' -> return e'
    Nothing -> do args' <- mapM (exprMapM f) args
                  return $ AFunCall t i fun isC args'
exprMapM f e@(AGenFor t gv len kind body lds) = do
  me <- f e
  case me of
    Just e' -> return e'
    Nothing -> do
      kind' <- case kind of
                 AGKPack {} -> return kind
                 AGKFold { agk_init = mi, agk_base = mb } -> do
                     mi' <- traverse (exprMapM f) mi
                     mb' <- traverse (exprMapM f) mb
                     return (kind { agk_init = mi', agk_base = mb' })
      body' <- exprMapM f body
      lds'  <- mapM (\(ADef i dt de ps) -> (\de' -> ADef i dt de' ps) <$> exprMapM f de) lds
      return $ AGenFor t gv len kind' body' lds'
exprMapM f e = do
  me <- f e
  return $ fromMaybe e me

-- ---------------
-- folding over an expression

exprFold :: (AExpr -> a -> a) -> a -> AExpr -> a
exprFold f v e@(APrim i t o args) =
  let v' = foldr (flip (exprFold f)) v args
  in f e v'
exprFold f v e@(AMethCall t i m args) =
  let v' = foldr (flip (exprFold f)) v args
  in f e v'
exprFold f v e@(ATuple t elems) =
  let v' = foldr (flip (exprFold f)) v elems
  in f e v'
exprFold f v e@(ATupleSel t expr n) =
  let v' = exprFold f v expr
  in f e v'
exprFold f v e@(ANoInlineFunCall t i fun args) =
  let v' = foldr (flip (exprFold f)) v args
  in f e v'
exprFold f v e@(AFunCall t i fun isC args) =
  let v' = foldr (flip (exprFold f)) v args
  in f e v'
exprFold f v e@(AGenFor _ _ _ kind body lds) =
  let v' = foldr (flip (exprFold f)) v (genKindExprs kind ++ [body] ++ map adef_expr lds)
  in f e v'
exprFold f v e = f e v

-- ---------------

-- action to action transform instead of expression to expression
class AActions a where
    mapAActions :: (AAction -> AAction) -> a -> a

instance (AActions a, AActions b) => AActions (a, b) where
    mapAActions f (a, b) = (mapAActions f a, mapAActions f b)

instance (AActions b) => AActions [b] where
    mapAActions f l = map (mapAActions f) l

instance AActions AAction where
    mapAActions f = f

instance AActions ARule where
    mapAActions f (ARule rid rps d wp p as asmps splitorig) = ARule rid rps d wp p (mapAActions f as) (mapAActions f asmps) splitorig

instance AActions AAssumption where
    mapAActions f asmp@(AAssumption { assump_actions = as }) = asmp { assump_actions = mapAActions f as }

instance AActions AIFace where
    mapAActions f d@(AIDef mid is wp p def fi asmps) = d { aif_assumps = mapAActions f asmps }
    mapAActions f (AIAction is wp p id rs fi) = AIAction is wp p id (mapAActions f rs) fi
    mapAActions f (AIActionValue is wp p id rs def fi) = AIActionValue is wp p id (mapAActions f rs) def fi
    mapAActions f c@(AIClock { }) = c
    mapAActions f r@(AIReset { }) = r
    mapAActions f r@(AIInout { }) = r

instance AActions APackage where
    mapAActions f pack = pack {
        apkg_interface = mapAActions f (apkg_interface pack),
        apkg_rules     = mapAActions f (apkg_rules pack)
    }


-- ---------------

-- rule to rule transform instead of expression to expression
class ARules a where
    mapARules :: (ARule -> ARule) -> a -> a

instance (ARules a, ARules b) => ARules (a, b) where
    mapARules f (a, b) = (mapARules f a, mapARules f b)

instance (ARules b) => ARules [b] where
    mapARules f l = map (mapARules f) l

instance ARules ARule where
    mapARules f = f

instance ARules AIFace where
    mapARules f d@(AIDef {}) = d
    mapARules f (AIAction is wp p id rs fi) = AIAction is wp p id (mapARules f rs) fi
    mapARules f (AIActionValue is wp p id rs def fi) = AIActionValue is wp p id (mapARules f rs) def fi
    mapARules f c@(AIClock { }) = c
    mapARules f r@(AIReset { }) = r
    mapARules f r@(AIInout { }) = r

instance ARules APackage where
    mapARules f pack = pack {
        apkg_interface = mapARules f (apkg_interface pack),
        apkg_rules     = mapARules f (apkg_rules pack)
    }


-- ---------------

-- lift an AId mapping function to an AExpr mapping function
-- XXX why does this not map over method Ids, for instance?
aIdFnToAExprFn :: (AId -> AId) -> (AExpr -> AExpr)
aIdFnToAExprFn fn (APrim aid ty op args) =
    APrim (fn aid) ty op (mapAExprs (aIdFnToAExprFn fn) args)
aIdFnToAExprFn fn (AMethCall ty aid mid args) =
    AMethCall ty (fn aid) mid (mapAExprs (aIdFnToAExprFn fn) args)
aIdFnToAExprFn fn (AMethValue ty aid mid) =
    AMethValue ty (fn aid) mid
aIdFnToAExprFn fn (ATuple ty exprs) =
    ATuple ty (mapAExprs (aIdFnToAExprFn fn) exprs)
aIdFnToAExprFn fn (ATupleSel ty expr n) =
    ATupleSel ty (aIdFnToAExprFn fn expr) n
aIdFnToAExprFn fn (ANoInlineFunCall ty aid fun args) =
    ANoInlineFunCall ty (fn aid) fun (mapAExprs (aIdFnToAExprFn fn) args)
aIdFnToAExprFn fn (AFunCall ty aid fun isC args) =
    AFunCall ty (fn aid) fun isC (mapAExprs (aIdFnToAExprFn fn) args)
aIdFnToAExprFn fn (ATaskValue ty aid fun isC cookie) =
    ATaskValue ty (fn aid) fun isC cookie
aIdFnToAExprFn fn (ASPort ty aid) = ASPort ty (fn aid)
aIdFnToAExprFn fn (ASParam ty aid) = ASParam ty (fn aid)
aIdFnToAExprFn fn (ASDef ty aid) = ASDef ty (fn aid)
aIdFnToAExprFn fn (ASInt aid ty v) = ASInt (fn aid) ty v
aIdFnToAExprFn fn (ASReal aid ty v) = ASReal (fn aid) ty v
aIdFnToAExprFn fn (ASStr aid ty s) = ASStr (fn aid) ty s
aIdFnToAExprFn fn (ASAny ty (Just e)) = ASAny ty (Just ((aIdFnToAExprFn fn) e))
aIdFnToAExprFn fn (AMGate ty aid cid) = AMGate ty (fn aid) cid
aIdFnToAExprFn fn (AGenFor ty gv len kind body lds) =
    let accIds = case kind of { AGKFold { agk_acc_var = av } -> [av]; _ -> [] }
        bound  = S.fromList (gv : accIds ++ [ i | ADef i _ _ _ <- lds ])
        fnInner i = if S.member i bound then i else fn i
        kind' = case kind of
                  AGKPack {} -> kind
                  AGKFold { agk_init = mi, agk_base = mb } ->
                      kind { agk_init = fmap (aIdFnToAExprFn fn) mi
                           , agk_base = fmap (aIdFnToAExprFn fn) mb }
        lds' = [ ADef i dt (aIdFnToAExprFn fnInner de) ps | ADef i dt de ps <- lds ]
    in  AGenFor ty gv len kind' (aIdFnToAExprFn fnInner body) lds'
aIdFnToAExprFn _ expr = expr -- identity function for everything without AIds

-- lift an AId mapping function to an AAction mapping function
aIdFnToAActionFn :: (AId -> AId) -> (AAction -> AAction)
aIdFnToAActionFn fn (ACall aid mid args) =
    ACall (fn aid) mid (mapAExprs (aIdFnToAExprFn fn) args)
aIdFnToAActionFn fn (AFCall aid fun isC args isA) =
    AFCall (fn aid) fun isC (mapAExprs (aIdFnToAExprFn fn) args) isA
aIdFnToAActionFn fn (ATaskAction aid fun isC cookie args temp ty isA) =
    let args' = mapAExprs (aIdFnToAExprFn fn) args
        temp' = (liftM fn) temp
    in ATaskAction (fn aid) fun isC cookie args' temp' ty isA

-- ---------------

-- topological sorting of ADefs
tsortADefs :: [ADef] -> [ADef]
tsortADefs ds =
--    trace ("tsortADefs enter " ++ show (length ds)) $
    -- ds_ids are the AIds from the input ADefs
    -- s is a OrdSet of AId from the input ADefs
    let
        ds_ids = (map adef_objid ds)
        s = S.fromList ds_ids
    -- g is a list of (AId, [AIds used by that ADef which are in 's'
    --   drop all other AIds (mostly AVars)
--        g = [(i, filter (`S.member` s) (aVars e)) | ADef i _ e <- ds ]
        g = zip ds_ids (map ((filter (`S.member` s)) . aVars . adef_expr) ds)
    -- tsort returns Left if there is a loop, Right if sorted
    in  case tsort g of
        Left is -> internalError ("tsortADefs: cyclic " ++ ppReadable is ++ ppReadable ds)
        Right is -> --trace ("tsortADefs exit " ++ show (length is)) $
    -- m is OrdMap of (AId of ADef, ADef) from input ADefs
            let m = M.fromList (zip ds_ids ds)
    -- get i is OrdMap lookup giving ADef in m from AId
                get i = case M.lookup i m of Just d -> d; Nothing -> internalError "tsortADefs: get"
    -- return ADefs in tsort-ed order removing AIds.
            in  map get is

-- ---------------

aBoolVar :: Id -> AExpr
aBoolVar i = ASDef aTBool i

aBoolPort :: Id -> AExpr
aBoolPort i = ASPort aTBool i

aNot :: AExpr -> AExpr
aNot = aNotLabel defaultAId

aAnd :: AExpr -> AExpr -> AExpr
aAnd = aAndLabel defaultAId

aOr :: AExpr -> AExpr -> AExpr
aOr = aOrLabel defaultAId

aNotLabel :: AId -> AExpr -> AExpr
aNotLabel _ (APrim aid t PrimBNot [e]) | t == aTBool = e
aNotLabel _ x                          | isTrue x    = aFalse
aNotLabel _ x                          | isFalse x   = aTrue
aNotLabel aid x                                      = APrim aid aTBool PrimBNot [x]

aAndLabel :: AId -> AExpr -> AExpr -> AExpr
aAndLabel _ x y                         | isTrue x                   = y
aAndLabel _ x y                         | isTrue y                   = x
aAndLabel _ x y                         | isFalse y || isFalse x     = aFalse
aAndLabel _ x y                         | x == y                     = x
aAndLabel aid (APrim _ t1 PrimBAnd es) (APrim _ t2 PrimBAnd fs)
                                        | t1 == aTBool, t2 == aTBool = APrim aid t1 PrimBAnd (es++fs)
aAndLabel aid x (APrim _ t PrimBAnd es) | t == aTBool                = APrim aid t PrimBAnd (x:es)
aAndLabel aid (APrim _ t PrimBAnd es) x | t == aTBool                = APrim aid t PrimBAnd (x:es)
aAndLabel aid x y                                                    = APrim aid aTBool PrimBAnd [x, y]

aAnds :: [AExpr] -> AExpr
aAnds = aAndsLabel defaultAId

aAndsLabel :: AId -> [AExpr] -> AExpr
aAndsLabel _ [] = internalError "ASyntaxUtil::aAnds null list"
aAndsLabel _ [e] = e
aAndsLabel aid es = if any isFalse es then aFalse else aAnds' (nub (filter (not . isTrue) es))
  where aAnds' []  = aTrue
        aAnds' [e] = e
        aAnds' es  = APrim aid aTBool PrimBAnd es


aOrLabel :: AId -> AExpr -> AExpr -> AExpr
aOrLabel _ x y                        | isFalse x                  = x
aOrLabel _ x y                        | isFalse y                  = y
aOrLabel _  x y                       | isTrue y || isTrue x       = aTrue
aOrLabel _  x y                       | x == y                     = x
aOrLabel aid (APrim _ t1 PrimBOr es) (APrim _ t2 PrimBOr fs)
                                      | t1 == aTBool, t2 == aTBool = APrim aid t1 PrimBOr (es++fs)
aOrLabel aid x (APrim _ t PrimBOr es) | t == aTBool                = APrim aid t  PrimBOr (x:es)
aOrLabel aid (APrim _ t PrimBOr es) x | t == aTBool                = APrim aid t  PrimBOr (x:es)
aOrLabel aid x y                                                   = APrim aid aTBool PrimBOr [x, y]


aOrs :: [AExpr] -> AExpr
aOrs = aOrsLabel defaultAId

aOrsLabel :: AId -> [AExpr] -> AExpr
aOrsLabel _ [] = internalError "ASyntaxUtil::aOrs null list"
aOrsLabel _ [e] = e
aOrsLabel aid es = if any isTrue es then aTrue else aOrs' (nub (filter (not . isFalse) es))
  where aOrs' []  = aFalse
        aOrs' [e] = e
        aOrs' es  = APrim aid aTBool PrimBOr es
