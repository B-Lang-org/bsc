module ISimplify(iSimplify) where

import Data.List((\\), findIndex)
import qualified Data.Map as M
import qualified Data.Set as S
import Util(fromJustOrErr)
import Flags(Flags, eagerPackUnpack)
import PreIds(idPack, idUnpack)
import PPrint
import IntLit
import ErrorUtil
import Id
import ISyntax
import ISyntaxSubst(eSubst, etSubst)
import Prim
import ISyntaxUtil(aitBit, isTrue, isFalse, isitActionValue_, isitActionValue, iDefsMap)
import ISyntaxXRef(mapIExprPosition)
import Eval
--import Debug.Trace
--import Util(traces)
--import Position

--
-- TODO
--  Useful transformations (from looking at .bo)
--   * let x = (a,b) in ... fst x ... snd x ...  -->  ... a ... b ...
--     note that the tuple transformation is important to inline dictionaries (I think)
--   * PrimConcat 0 n n _ x  -->  x
--   * let d = Literal-Bits n in ... .fromInteger d NNN  -->   NNN

iSimplify :: (NFData a) => Flags -> IPackage a -> IPackage a
iSimplify flags (IPackage pi lps ps ds atfCache) =
    let eager = eagerPackUnpack flags
    in  IPackage pi lps ps ({-iSimpDefs-} (iSimpDefs eager (iSimpDefs eager ds))) atfCache        -- XXX

iSimpDefs :: NFData a => Bool -> [IDef a] -> [IDef a]
iSimpDefs eager ds = fixUpDefs $ iDefsMap (iSimp eager True) ds

iSimp :: (NFData a) => Bool -> Bool -> IExpr a -> IExpr a
iSimp eager n (ILam i t e) = ILam i t (iSimp eager n e)
iSimp eager n (IAps e ts as) = iSimpAp' eager n (iSimp eager n (expDef e)) ts (map (iSimp eager n) as)
iSimp _ _ e@(IVar _) = e
iSimp eager n (ILAM i k e) = ILAM i k (iSimp eager n e)
iSimp _ _ e@(ICon _ _) = e
iSimp _ _ e = internalError ("iSimp: " ++ ppReadable e)

expDef :: IExpr a -> IExpr a
expDef (ICon _ (ICDef _ e)) | isHarmless e = e
expDef e = e

iSimpAp' :: NFData a => Bool -> Bool -> IExpr a -> [IType] -> [IExpr a] -> IExpr a
iSimpAp' eager b f ts es = mapIExprPosition True (f, iSimpAp eager b f ts es)

iSimpAp :: (NFData a) => Bool -> Bool -> IExpr a -> [IType] -> [IExpr a] -> IExpr a
iSimpAp eager n (ILAM i _ e) (t:ts) as = iSimpAp eager n (etSubst i t e) ts as
iSimpAp eager n (ILam i _ e) [] (a:as)
    | not (isKeepId i) && (isTriv a || countOcc i e <= 1) =
        let e' = eSubst i a e
        in iSimpAp eager n e' [] as
iSimpAp _ _ (ICon _ (ICPrim _ prim)) ts es | m /= Nothing = r
  where m = doPrim prim ts es
        r = fromJustOrErr "iSimpAp ICPrim Nothing" m
-- Under -hack-eager-pack-unpack (a debugging aid, see FlagsDecode), resolve
-- pack/unpack coercion primitives against statically-known dictionaries,
-- like the ICSel case below does for method selections -- restoring the
-- static resolution a compiler without coercion holding performs.  The
-- method is located by field name (not a hard-coded slot) so a change to
-- the Bits class shape cannot silently pick the wrong field.
-- Zero- and one-bit coercions are resolved unconditionally when the
-- dictionary is statically known: the evaluator never holds them (a
-- lawful one-bit instance is at most an inverter -- there is no
-- cancellation win to defer for -- and held one-bit values would
-- otherwise permeate the condition machinery), so resolving them here
-- restores the old static folding for Bool logic and does the unfold
-- once per .bo instead of once per elaboration use.
iSimpAp eager n (ICon _ (ICPrim _ p)) ts (dict : es)
    | p == PrimPack || p == PrimUnpack, n,
      eager || smallWidth ts,
      Just meth <- selectDictMethod meth_i dict
    = iSimpAp eager n meth [] es
  where meth_i = if p == PrimPack then idPack else idUnpack
        smallWidth [_, ITNum w] = w <= 1
        smallWidth _ = False
iSimpAp eager n f@(ICon _ (ICSel { selNo = k })) ts
        es@(def : as) | n && m /= Nothing = {-trace (ppReadable (IAps f ts es, e'))-} e'
  where m = selectTuple (fromInteger k) def
        e = fromJustOrErr "iSimpAp ICSel Nothing" m
        e' = iSimpAp eager n e [] as
iSimpAp _ _ e [] [] = e -- iSimp has already been called
iSimpAp _ _ f ts es = IAps f ts es

selectTuple :: (NFData a) => Int -> IExpr a -> Maybe (IExpr a)
selectTuple k (ICon di (ICDef { iConDef = def@(IAps (ICon _ (ICTuple { })) _ ms) })) | di `notElem` dVars e = Just e
  where e = ms !! k
selectTuple k (IAps (ICon iii (ICDef { iConDef = body })) ts []) =
        -- trace ("getTuple " ++ ppReadable (iii,body)) $
        case iSimpAp False False body ts [] of
        IAps (ICon _ (ICTuple { })) _ ms -> Just $ ms !! k
        _ -> Nothing
selectTuple _ _ = Nothing

-- like selectTuple, but locating the field by name in the dictionary's
-- fieldIds (used for the pack/unpack coercion primitives)
selectDictMethod :: (NFData a) => Id -> IExpr a -> Maybe (IExpr a)
selectDictMethod meth (ICon di (ICDef { iConDef = IAps (ICon _ (ICTuple { fieldIds = fs })) _ ms }))
    | Just k <- findIndex (qualEq meth) fs,
      (e : _) <- drop k ms, di `notElem` dVars e = Just e
selectDictMethod meth (IAps (ICon _ (ICDef { iConDef = body })) ts []) =
        case iSimpAp False False body ts [] of
        IAps (ICon _ (ICTuple { fieldIds = fs })) _ ms
            | Just k <- findIndex (qualEq meth) fs,
              (e : _) <- drop k ms -> Just e
        _ -> Nothing
selectDictMethod _ _ = Nothing

-- XXX should we do more PrimOps here?
doPrim :: PrimOp -> [IType] -> [IExpr a] -> Maybe (IExpr a)
doPrim PrimIntegerToBit [t@(ITNum s)] [ICon i l@(ICInt { iVal = v })] | ilValue v >= 0 &&
                                                                        s >=0 &&
                                                                        ilValue v < 2^s = Just $ ICon i (l { iConType = aitBit t })
doPrim PrimOrd          [t,s] [IAps (ICon _ (ICPrim _ PrimChr)) [s',t'] [e]] | s == s' && t == t' = Just e
doPrim PrimIf _ [c, t, e] | isTrue  c = Just t
                          | isFalse c = Just e
doPrim _ _ _ = Nothing

{-
data Occ = None | One | Many
  deriving(Eq)
-}


countOcc :: Id -> IExpr a -> Int
countOcc i e = countOcc' i e 0

countOcc' :: Id -> IExpr a -> Int -> Int
countOcc' _ _ occ | occ > 1   = occ
countOcc' i (ILam i' _ e) occ = if i == i' then occ else countOcc' i e occ
countOcc' i (IAps f _ es) occ = foldr (countOcc' i) (countOcc' i f occ) es
countOcc' i (IVar i') occ     = if i == i' then occ + 1 else occ
countOcc' i (ILAM _ _ e) occ  = countOcc' i e occ
countOcc' _ _ occ             = occ

{-
size :: IExpr -> Int
size (ILam _ _ e) = size e
size (IAps f _ es) = size f + sum (map size es) + length es
size (ILAM _ _ e) = size e
size _ = 0
-}

isTriv :: IExpr a -> Bool
isTriv (IVar _) = True
-- do not inline ActionValue constants
-- may break correlations for foreign functions
isTriv (ICon _ ci) | isitActionValue_ t || isitActionValue t = False
  where t = iConType ci
isTriv (ICon _ (ICInt { })) = True
isTriv (ICon _ (ICReal { })) = True
isTriv (ICon _ (ICChar { })) = True
isTriv (ICon _ (ICString { })) = True
isTriv (ICon _ (ICUndet { })) = True
isTriv (ICon _ (ICTuple { fieldIds = [] })) = True
isTriv (ICon _ (ICDef { })) = True
isTriv _ = False

isHarmless :: IExpr a -> Bool
isHarmless e =
        --trace (ppReadable (e, onlySimple e, isPerm [] e)) $
        onlySimple e && isPerm [] e

-- expression is a proper combinator: somehow permutes arguments and constants
-- has no free variables and no embedded lambda expressions
--   is: accumulated list of lambda-bound parameters
isPerm :: [Id] -> IExpr a -> Bool
isPerm is (ILAM _ _ e) = isPerm is e
isPerm is (ILam i _ e) = isPerm (i:is) e
isPerm is e = null (gVars e \\ is)

gVars :: IExpr a -> [Id]
gVars (ILam i t e) = gVars e
gVars (IVar i) = [i]
gVars (ILAM i _ e) = gVars e
gVars (IAps f ts es) = gVars f ++ concatMap gVars es
gVars (ICon _ _) = []
gVars (IRefT _ _ _ _) = []

-- computes the top-level definitions the expression depends onb
-- dVars :: IExpr a -> [Id]
-- dVars (ILam _ _ e) = dVars e
-- dVars (IVar _) = []
-- dVars (ILAM _ _ e) = dVars e
-- dVars (IAps f _ es) = dVars f ++ concatMap dVars es
-- dVars (ICon i (ICDef { })) = [i]
-- dVars (ICon _ _) = []
-- dVars (IRefT _ _ _ _) = []

dVars :: IExpr a -> S.Set Id
dVars e = dVars' S.empty e

-- auxiliary function to guard against circular traversals
-- and to accumulate definitions that have been processed
dVars' :: S.Set Id -> IExpr a -> S.Set Id
dVars' ids (ILam _ _ e) = dVars' ids e
dVars' ids (IVar _) = ids
dVars' ids (ILAM _ _ e) = dVars' ids e
-- accumulate vars with a fold so we do not waste work processing the
-- same definitions over and over again across f and es.
dVars' ids (IAps f _ es) = foldl dVars' (dVars' ids f) es
-- guarding against circular traversal
dVars' ids (ICon i (ICDef { })) | i `S.member` ids = ids
dVars' ids (ICon i (ICDef {iConDef = e})) = dVars' (S.insert i ids) e
dVars' ids (ICon _ _) = ids
dVars' ids (IRefT _ _ _ _) = ids

onlySimple :: IExpr a -> Bool
onlySimple (ILam _ _ e) = onlySimple e
onlySimple (ILAM _ _ e) = onlySimple e
onlySimple (IAps f _ es) = onlySimple f && all onlySimple es
onlySimple (IVar _) = True
onlySimple (ICon _ (ICPrim { })) = True
onlySimple (ICon _ (ICInt { })) = True
onlySimple (ICon _ (ICReal { })) = True
onlySimple (ICon _ (ICChar { })) = True
onlySimple (ICon _ (ICString { })) = True
onlySimple (ICon _ (ICUndet { })) = True
onlySimple (ICon _ (ICTuple { fieldIds = [] })) = True
-- note that foreign function calls are not simple
onlySimple e = False

-----

-- should combine with FixupDefs

fixUpDefs :: [IDef a] -> [IDef a]
fixUpDefs ds =
    let m = M.fromList [ (i, e) | IDef i _ e _ <- ds ]
    in  iDefsMap (fixUp m) ds

fixUp :: M.Map Id (IExpr a) -> IExpr a -> IExpr a
fixUp m (ILam i t e) = ILam i t (fixUp m e)
fixUp m (ILAM i k e) = ILAM i k (fixUp m e)
fixUp m (IAps f ts es) = IAps (fixUp m f) ts (map (fixUp m) es)
fixUp m (ICon i (ICDef t d)) = ICon i (ICDef t (M.findWithDefault d i m))
fixUp m e = e
