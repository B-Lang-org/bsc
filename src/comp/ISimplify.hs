module ISimplify(iSimplify, iSimplifyStats) where

import Data.List((\\), findIndex)
import Data.Graph(stronglyConnComp, SCC(..))
import qualified Data.Map as M
import qualified Data.Set as S
import Util(fromJustOrErr)
import IOUtil(progArgs)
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
import Data.IORef(IORef, newIORef, readIORef, modifyIORef')
import System.IO.Unsafe(unsafePerformIO, unsafeDupablePerformIO)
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

-- The two maps are the def bodies the self-reference guard of
-- selectTuple and selectDictMethod is answered from (SelfRefMemo
-- below): the bodies fixupDefs wired the ICDef nodes to, for this
-- package's defs and the imported ones (bsc.hs's alldefs), which give
-- the cycle map, and the bodies iSimpDicts left for this package's
-- dictionary defs (the only bodies it changes), which give the sets.
iSimplify :: (NFData a) => Flags -> M.Map Id (IExpr a) -> M.Map Id (IExpr a)
          -> IPackage a -> IPackage a
iSimplify flags alldefs dictBodies (IPackage pi lps ps ds) =
    let memo1 = SelfRefMemo { memoEager = eagerPackUnpack flags,
                              memoCycles = cycleMap alldefs dictBodies ds,
                              memoDicts = M.empty }
        memo2 = memo1 { memoDicts = M.mapWithKey reachSet dictBodies }
    in  IPackage pi lps ps ({-iSimpDefs-} (iSimpDefs memo2 (iSimpDefs memo1 ds)))        -- XXX

iSimpDefs :: NFData a => SelfRefMemo -> [IDef a] -> [IDef a]
iSimpDefs memo ds = fixUpDefs $ iDefsMap (iSimp memo True) ds

iSimp :: (NFData a) => SelfRefMemo -> Bool -> IExpr a -> IExpr a
iSimp memo n (ILam i t e) = ILam i t (iSimp memo n e)
iSimp memo n (IAps e ts as) = iSimpAp' memo n (iSimp memo n (expDef e)) ts (map (iSimp memo n) as)
iSimp _ _ e@(IVar _) = e
iSimp memo n (ILAM i k e) = ILAM i k (iSimp memo n e)
iSimp _ _ e@(ICon _ _) = e
iSimp _ _ e = internalError ("iSimp: " ++ ppReadable e)

expDef :: IExpr a -> IExpr a
expDef (ICon _ (ICDef _ e)) | isHarmless e = e
expDef e = e

iSimpAp' :: NFData a => SelfRefMemo -> Bool -> IExpr a -> [IType] -> [IExpr a] -> IExpr a
iSimpAp' memo b f ts es = mapIExprPosition True (f, iSimpAp memo b f ts es)

iSimpAp :: (NFData a) => SelfRefMemo -> Bool -> IExpr a -> [IType] -> [IExpr a] -> IExpr a
iSimpAp memo n (ILAM i _ e) (t:ts) as = iSimpAp memo n (etSubst i t e) ts as
iSimpAp memo n (ILam i _ e) [] (a:as)
    | not (isKeepId i) && (isTriv a || countOcc i e <= 1) =
        let e' = eSubst i a e
        in iSimpAp memo n e' [] as
iSimpAp _ _ (ICon _ (ICPrim _ prim)) ts es | m /= Nothing = r
  where m = doPrim prim ts es
        r = fromJustOrErr "iSimpAp ICPrim Nothing" m
-- Under -hack-eager-pack-unpack (a debugging aid, see IExpand), resolve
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
iSimpAp memo n (ICon _ (ICPrim _ p)) ts (dict : es)
    | p == PrimPack || p == PrimUnpack, n,
      memoEager memo || smallWidth ts,
      Just meth <- selectDictMethod memo meth_i dict
    = iSimpAp memo n meth [] es
  where meth_i = if p == PrimPack then idPack else idUnpack
        smallWidth [_, ITNum w] = w <= 1
        smallWidth _ = False
iSimpAp memo n f@(ICon _ (ICSel { selNo = k })) ts
        es@(def : as) | n && m /= Nothing = {-trace (ppReadable (IAps f ts es, e'))-} e'
  where m = selectTuple memo (fromInteger k) def
        e = fromJustOrErr "iSimpAp ICSel Nothing" m
        e' = iSimpAp memo n e [] as
iSimpAp _ _ e [] [] = e -- iSimp has already been called
iSimpAp _ _ f ts es = IAps f ts es

selectTuple :: (NFData a) => SelfRefMemo -> Int -> IExpr a -> Maybe (IExpr a)
selectTuple memo k (ICon di (ICDef { iConDef = IAps (ICon _ (ICTuple { })) _ ms }))
  | k >= 0, (e : _) <- drop k ms = if notSelfRef memo di e then Just e else Nothing
  | otherwise = noSuchField di k ms
selectTuple memo k (IAps (ICon di (ICDef { iConDef = body })) ts []) =
        case iSimpAp memo False body ts [] of
        IAps (ICon _ (ICTuple { })) _ ms
            | k >= 0, (e : _) <- drop k ms -> Just e
            | otherwise -> noSuchField di k ms
        _ -> Nothing
selectTuple _ _ _ = Nothing

-- The selector and the tuple come from one struct type, so a field
-- number outside the tuple means the input is inconsistent.
noSuchField :: Id -> Int -> [IExpr a] -> b
noSuchField di k ms =
    internalError ("ISimplify.selectTuple: no field " ++ show k ++
                   " in a tuple of " ++ show (length ms) ++ ": " ++ ppReadable di)

-- like selectTuple, but locating the field by name in the dictionary's
-- fieldIds (used for the pack/unpack coercion primitives under
-- -hack-eager-pack-unpack)
selectDictMethod :: (NFData a) => SelfRefMemo -> Id -> IExpr a -> Maybe (IExpr a)
selectDictMethod memo meth (ICon di (ICDef { iConDef = IAps (ICon _ (ICTuple { fieldIds = fs })) _ ms }))
    | Just k <- findIndex (qualEq meth) fs,
      (e : _) <- drop k ms, notSelfRef memo di e = Just e
selectDictMethod memo meth (IAps (ICon _ (ICDef { iConDef = body })) ts []) =
        case iSimpAp memo False body ts [] of
        IAps (ICon _ (ICTuple { fieldIds = fs })) _ ms
            | Just k <- findIndex (qualEq meth) fs, (e : _) <- drop k ms -> Just e
        _ -> Nothing
selectDictMethod _ _ _ = Nothing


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

-- -----
-- The self-reference guard of selectTuple and selectDictMethod,
-- "di `notElem` dVars e": the selected dictionary di must not be
-- reachable from the selected field e of its tuple body through the
-- ICDef nodes.  dVars e walks e's whole closure at every selection
-- site.  The guard is answered instead from a cycle map and per-def
-- sets that are computed once (SelfRefMemo), and by that walk only
-- where they cannot say.
--
-- The bodies.  fixupDefs wires every ICDef node to the wired body of
-- its def (a node carries a position-restamped copy of it that shares
-- its payloads: ISyntaxXRef.updateIExprPosition keeps the IConInfo),
-- and the nodes inside a wired body carry wired bodies.  iSimpDicts,
-- and then each pass here (fixUpDefs below), rewires the nodes that
-- stand in a def body of this package to the bodies in a map that is
-- built before the rewiring, so no node inside a map body is rewired.
-- A selection site reads its field out of the body that its def node
-- carries.  A direct reference d inside a selected field therefore
-- carries
--  - in the first pass the wired body of d: the field lies in a body
--    as iSimpDicts left it, whose ICDef nodes are the ones fixupDefs
--    made (simpExpr inlines a dictionary constructor's wired body; the
--    substitutions return ICDef nodes unchanged), or in a wired body;
--  - in the second pass the wired body of d or the body iSimpDicts
--    left for d (a node of the first pass's input, which the first
--    pass returns unchanged), and never a body the first pass
--    produced.  (This is why fixUpDefs must not tie the knot the way
--    FixupDefs does.)  Which of the two it carries is not recorded on
--    the node.
--
-- memoCycles gives, for each def on a cycle of the wired bodies, its
-- strongly connected component.  Every reference in any body of a def
-- (wired, left by iSimpDicts, or simplified) was copied from a body
-- that the def reaches through wired bodies.  So the walk, once it
-- expands a direct reference d, stays among the defs that d reaches
-- through wired bodies, and d is itself reached from di, in whose
-- field it stands: the walk can find di through d only if the two lie
-- on one cycle.  If no direct reference of e is di or lies on one
-- cycle with di, the walk does not find di.  A def on no cycle
-- therefore costs no walk at any of its selection sites.
--
-- memoDicts gives, for a dictionary def d of this package (the only
-- defs whose body iSimpDicts changes), the defs the walk visits when
-- it expands a node of d that carries the body iSimpDicts left, with
-- nothing but d visited (d first, as dVars' inserts a def before it
-- walks the body).  Let d be the first direct reference of
-- e, in the walk's order, that lies on one cycle with di.  The
-- references before d reach no def of that cycle, so none of its defs
-- is visited when the walk expands d.  If d's node carries the wired
-- body (or a body iSimpDicts left unchanged, which has the same
-- references), the walk follows wired bodies from there and finds di,
-- because d reaches di.  If it carries a body iSimpDicts changed and
-- di is in memoDicts' set for d, the walk finds di too: a chain from
-- d to di passes only defs of the cycle.  If di is not in that set
-- (iSimpDicts dropped a dictionary argument and with it the path),
-- the answer depends on the body the node carries, and the site is
-- answered by the original walk over e.
--
-- The walk over e has the shape of dVars' (the same recursion, the
-- accumulator demanded at the same ICDef nodes), so the outer nodes of
-- e, which in the second pass are the first pass's lazy result, are
-- forced in the order the original walk forced them.  The cycle map
-- and the sets read only bodies that are already forced (the fixup and
-- isimpdicts dumps) or imported bodies that are decoded on demand.
-- Decoding can intern a name only if it is not in the string table
-- that was interned when the .bo was loaded (BinData: a built-in name
-- that a reader forces); the test compares the intern table with the
-- original walk's.
--
-- -check-isimplify-memo also runs the original walk at every site and
-- raises an internal error when the two answers differ.  It compares
-- the answers, not the bodies: a site that falls back to the walk is
-- compared with itself.  -hack-no-isimplify-memo keeps the original
-- walk and takes precedence, so with both flags nothing is checked.
-- Both are argv strings in FlagsDecode.traceflags.
--
-- Under -trace-ctype-stats (sums over the whole bsc process, which can
-- compile several packages): isimplify.query guards evaluated,
-- isimplify.self_ref of them answered self-referential (the selection
-- is left alone), isimplify.off_cycle direct references that are not
-- on one cycle with di, isimplify.memo_ref direct references that are
-- and were answered without the walk, isimplify.memo_fill sets
-- computed (one closure walk each), isimplify.memo_walk sites answered
-- by the original walk because a set did not hold di.
data SelfRefMemo = SelfRefMemo {
    memoEager :: !Bool,
    memoCycles :: M.Map Id Int,
    memoDicts :: M.Map Id (S.Set Id)
  }

-- The defs that lie on a cycle of the wired bodies, each with the
-- number of its strongly connected component.  Only the part of the
-- graph that this package's defs reach is built, once for both passes.
-- A def of this package that iSimpDicts did not change is read from
-- ds: its body there has the references of its wired body and is
-- already forced, while its entry in alldefs is a copy that nothing
-- else reads.
cycleMap :: M.Map Id (IExpr a) -> M.Map Id (IExpr a) -> [IDef a] -> M.Map Id Int
cycleMap alldefs dictBodies ds =
    M.fromList [ (i, n) | (n, CyclicSCC is) <- zip [0 ..] (stronglyConnComp nodes),
                          i <- is ]
  where nodes = [ (i, i, rs) | (i, rs) <- M.toList (go M.empty roots) ]
        roots = [ i | IDef i _ _ _ <- ds ]
        own = M.fromList [ (i, e) | IDef i _ e _ <- ds, i `M.notMember` dictBodies ]
        body i = case M.lookup i own of
                   Nothing -> M.lookup i alldefs
                   found -> found
        go m [] = m
        go m (i : todo)
            | i `M.member` m = go m todo
            | otherwise = let rs = maybe [] directRefs (body i)
                          in  go (M.insert i rs m) (rs ++ todo)

-- whether two defs lie on one cycle of the wired bodies
onOneCycle :: M.Map Id Int -> Id -> Id -> Bool
onOneCycle cycles a b =
    case M.lookup a cycles of
      Nothing -> False
      Just n -> M.lookup b cycles == Just n

-- a memoDicts entry: the defs the original walk visits when it expands
-- a node of d carrying this body with nothing else visited
reachSet :: Id -> IExpr a -> S.Set Id
reachSet d body = bumpISimp cnISimpMemoFill (dVars' (S.singleton d) body)

-- (the counters are bumped through a per-call value, as a bump on a
-- Bool a guard has fixed would be floated out as a constant)
notSelfRef :: SelfRefMemo -> Id -> IExpr a -> Bool
notSelfRef memo di e
    | not useSelfRefMemo = tally walk
    | checkSelfRefMemo && r /= walk =
        internalError ("ISimplify.notSelfRef: memo disagrees with the walk: "
                       ++ ppReadable (di, r, directRefs e))
    | otherwise = tally r
  where walk = di `notElem` dVars e
        r = case notSelfRef' memo di (Just True) e of
              Just b -> b
              Nothing -> bumpISimp cnISimpMemoWalk e `seq` walk
        tally b = bumpISimp cnISimpQuery e `seq`
                  (if b then b else bumpISimp cnISimpSelfRef e `seq` b)

-- the walk over e, in the shape of dVars': the accumulator is the
-- conjunction over the direct references met so far, Nothing once one
-- could not be answered without the walk, and it is demanded at each
-- ICDef node, where dVars' demands its visited set (the lazy foldl is
-- dVars''s, not an oversight)
notSelfRef' :: SelfRefMemo -> Id -> Maybe Bool -> IExpr a -> Maybe Bool
notSelfRef' memo di ok (ILam _ _ e) = notSelfRef' memo di ok e
notSelfRef' _ _ ok (IVar _) = ok
notSelfRef' memo di ok (ILAM _ _ e) = notSelfRef' memo di ok e
notSelfRef' memo di ok (IAps f _ es) =
    foldl (notSelfRef' memo di) (notSelfRef' memo di ok f) es
notSelfRef' memo di ok (ICon d (ICDef { })) =
    ok `seq` r `seq` (case (ok, r) of
                        (Just o, Just r') -> Just $! (o && not r')
                        _ -> Nothing)
  where r = reaches memo di d
notSelfRef' _ _ ok (ICon _ _) = ok
notSelfRef' _ _ ok (IRefT _ _ _ _) = ok

-- whether the walk finds di through the def d, referenced directly in
-- the field (see SelfRefMemo): Nothing when that depends on the body
-- that d's node carries
reaches :: SelfRefMemo -> Id -> Id -> Maybe Bool
reaches memo di d
    | d == di = Just True
    | not (onOneCycle (memoCycles memo) di d) =
        bumpISimp cnISimpOffCycle d `seq` Just False
    | otherwise =
        case fmap (S.member di) (M.lookup d (memoDicts memo)) of
          Just False -> Nothing
          _ -> bumpISimp cnISimpMemoRef d `seq` Just True

-- the defs an expression references directly, in the order dVars'
-- meets them (for the cycle map and the oracle's error)
directRefs :: IExpr a -> [Id]
directRefs e0 = go e0 []
  where go (ILam _ _ e) acc = go e acc
        go (ILAM _ _ e) acc = go e acc
        go (IAps f _ es) acc = go f (foldr go acc es)
        go (ICon i (ICDef { })) acc = i : acc
        go _ acc = acc

{-# NOINLINE useSelfRefMemo #-}
useSelfRefMemo :: Bool
useSelfRefMemo = not ("-hack-no-isimplify-memo" `elem` progArgs)

{-# NOINLINE checkSelfRefMemo #-}
checkSelfRefMemo :: Bool
checkSelfRefMemo = "-check-isimplify-memo" `elem` progArgs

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
-- (but not by tying the knot: the map must hold the bodies as they are
-- before the rewiring, see SelfRefMemo)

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

{-# NOINLINE isimpStatsOn #-}
isimpStatsOn :: Bool
isimpStatsOn = "-trace-ctype-stats" `elem` progArgs

{-# NOINLINE cnISimpQuery #-}
cnISimpQuery :: IORef Int
cnISimpQuery = unsafePerformIO (newIORef 0)

{-# NOINLINE cnISimpSelfRef #-}
cnISimpSelfRef :: IORef Int
cnISimpSelfRef = unsafePerformIO (newIORef 0)

{-# NOINLINE cnISimpOffCycle #-}
cnISimpOffCycle :: IORef Int
cnISimpOffCycle = unsafePerformIO (newIORef 0)

{-# NOINLINE cnISimpMemoRef #-}
cnISimpMemoRef :: IORef Int
cnISimpMemoRef = unsafePerformIO (newIORef 0)

{-# NOINLINE cnISimpMemoFill #-}
cnISimpMemoFill :: IORef Int
cnISimpMemoFill = unsafePerformIO (newIORef 0)

{-# NOINLINE cnISimpMemoWalk #-}
cnISimpMemoWalk :: IORef Int
cnISimpMemoWalk = unsafePerformIO (newIORef 0)

{-# NOINLINE bumpISimp #-}
bumpISimp :: IORef Int -> b -> b
bumpISimp ref x
  | isimpStatsOn = unsafeDupablePerformIO (modifyIORef' ref (+1) >> return x)
  | otherwise = x

iSimplifyStats :: IO [(String, Int)]
iSimplifyStats = mapM (\(k, r) -> (,) k <$> readIORef r)
    [ ("isimplify.query", cnISimpQuery)
    , ("isimplify.self_ref", cnISimpSelfRef)
    , ("isimplify.off_cycle", cnISimpOffCycle)
    , ("isimplify.memo_ref", cnISimpMemoRef)
    , ("isimplify.memo_fill", cnISimpMemoFill)
    , ("isimplify.memo_walk", cnISimpMemoWalk)
    ]
