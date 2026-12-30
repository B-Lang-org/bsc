-- Ground evaluation of associated type functions (ATFs) directly from
-- the instance declarations in the symbol table.
--
-- An ATF's semantics is the set of equations its class's instances
-- declare: each instance contributes one equation (head patterns at the
-- ATF's parameter positions, result at the target position, plus the
-- instance context).  Reduction of a fully applied application at
-- ground arguments (no type variables anywhere) commits to the unique
-- most-specific instance whose head matches, then runs the instance
-- context's functional dependencies at ground types to bind whatever
-- variables the result still mentions.
--
-- Applications over type variables stay dormant until substitution
-- grounds them; satisfiability of the matched instance's context is
-- already checked at the original use site.
--
-- The equations decide by matching alone.  An application that they
-- leave open (an instance context that needs arithmetic inversion, or
-- matching instances whose heads the ATF's parameters do not order) is
-- answered by the typechecker.

module ATFRules(
    ATFRules,
    buildATFRules,
    atfReduceGround,
    atfReduceGroundApp,
    atfReduceInType
) where

import qualified Data.Map as M
import qualified Data.IntMap.Strict as IM
import qualified Data.IntSet as IS
import Data.IORef(IORef, newIORef, readIORef, atomicModifyIORef')
import Data.Maybe(fromMaybe, isJust)
import Control.Monad(foldM, guard)
import System.IO.Unsafe(unsafePerformIO, unsafeDupablePerformIO)

import Id(Id)
import ErrorUtil(internalError)
import Position(noPosition)
import PPrint(ppReadable)
import Flags(Flags)
import CType(Type(..), TyVar(..), TyCon(..), Kind(..), TISort(..),
             CTypeclass(..))
import Pred(Pred(..), Qual(..), Class(..), Inst(..), expandSyn,
            removePredPositions)
import Subst(Types(..))
import StdPrel(isPreClass)
import PreIds(idDiv)
import SymTab(SymTab, findSClass)
import TCMisc(expandSynN)
import ISyntax(IType(..), IKind(..))
import IType(iTypeNodeId, iTypeAtfFree)
import ISyntaxSubst(tSubstBatch)

-- The rules are views of the instance declarations already in the
-- symbol table; nothing here is captured from solver runs.  A reduction
-- depends on the instances of this table, so what a rule set remembers
-- belongs to the rule set: every table gets its own memo.
data ATFRules = ATFRules Flags SymTab (IORef ATFMemo)

data ATFMemo = ATFMemo
    { -- ground applications, by the intern unique of the node
      memoApps  :: !(IM.IntMap (Maybe IType))
      -- the declared instances of a class as patterns, by class and
      -- positions
    , memoCands :: !(M.Map (CTypeclass, [Int], [Int]) [Cand])
      -- A shallower sibling must not lend a deeper resolution its fuel.
    , memoOuts  :: !(M.Map (CTypeclass, [Int], [Int], [IType], Int) [IType])
    }

-- The memo is created inside one action together with the value that
-- holds the arguments, so it cannot float out of the function and
-- become one memo for the whole process.
{-# NOINLINE buildATFRules #-}
buildATFRules :: Flags -> SymTab -> ATFRules
buildATFRules flags symt = unsafePerformIO $ do
    memo <- newIORef (ATFMemo IM.empty M.empty M.empty)
    return (ATFRules flags symt memo)

-- Bounds recursion through nested reductions and context solving.
maxFuel :: Int
maxFuel = 4096

-- Ground reductions memoize per applied-node intern unique at constant
-- maxFuel (never cache variable-fuel verdicts, where Nothing conflates
-- no-equation with fuel-out).
--
-- Reduce through the memo of the rule set, keyed on the intern unique
-- of the full application node.  An application that the equations
-- leave open goes to the typechecker once; its answer is kept as well.
atfReduceGroundApp :: ATFRules -> IType -> Id -> TISort -> [IType]
                   -> Maybe IType
atfReduceGroundApp rules@(ATFRules _ _ memo) app atfId so args =
  unsafeDupablePerformIO $ do
    let u = iTypeNodeId app
    m0 <- readIORef memo
    case IM.lookup u (memoApps m0) of
      Just r -> return r
      Nothing -> do
        let r = case atfReduceGround rules atfId so args of
                  Nothing -> solverReduce rules app
                  res     -> res
        -- force the type as well, so that the memo holds no thunk
        case r of
          Just t  -> t `seq` return ()
          Nothing -> return ()
        atomicModifyIORef' memo
            (\ m -> (m { memoApps = IM.insert u r (memoApps m) }, ()))
        return r

-- The typechecker's answer for a ground application.  Nothing when the
-- typechecker leaves the application in place as well.
solverReduce :: ATFRules -> IType -> Maybe IType
solverReduce (ATFRules flags symt _) app =
    let t = cvtType (expandSynN flags symt (uncvtType app))
    in  if atfHead t then Nothing else Just t
  where atfHead (ITAp f _) = atfHead f
        atfHead (ITCon _ _ (TIatf {})) = True
        atfHead _ = False

-- Reduce a fully-applied ATF application with ground arguments to its
-- normal form.  Nothing means no equation matched, the match was
-- ambiguous, an instance context could not be grounded, or fuel ran out.
atfReduceGround :: ATFRules -> Id -> TISort -> [IType] -> Maybe IType
atfReduceGround rules atfId so args =
    case so of
      TIatf { atf_param_idxs = pIdxs }
        | length args /= length pIdxs ->
            internalError ("ATFRules.atfReduceGround: not fully applied: " ++
                           ppReadable (atfId, args))
        | otherwise -> reduceATF rules maxFuel atfId so args
      _ -> internalError ("ATFRules.atfReduceGround: not an ATF tycon: " ++
                          ppReadable atfId)

-- Reduce every ground ATF application in a type, leaving all other
-- structure (including type variables) untouched.  Returns Nothing if
-- the type contains a dormant ATF application over type variables or a
-- ground one that the equations leave open.  An ATF whose result is a
-- type constructor can be applied to more arguments than it has
-- parameters: the saturated prefix is reduced, and the result applied
-- to the remaining arguments is reduced again.
atfReduceInType :: ATFRules -> IType -> Maybe IType
atfReduceInType rules t0 = go maxFuel t0
  where
    go _ t | iTypeAtfFree t = Just t
    go fuel _ | fuel <= 0 = Nothing
    go fuel (ITForAll i k b) = ITForAll i k `fmap` go (fuel - 1) b
    go fuel t@(ITAp _ _) =
      case unapply t [] of
        (ITCon atfId _ so@(TIatf { atf_param_idxs = pIdxs }), as)
          | (as1, rest) <- splitAt (length pIdxs) as
          , length as1 == length pIdxs -> do
              as1' <- mapM (go (fuel - 1)) as1
              hd <- if all isGround as1'
                      then reduceATF rules (fuel - 1) atfId so as1'
                      else Nothing
              if null rest
                then Just hd
                else go (fuel - 1) (foldl' ITAp hd rest)
        (f, as) -> do
              as' <- mapM (go (fuel - 1)) as
              Just (foldl' ITAp f as')
    go _ t = Just t
    unapply (ITAp f a) as = unapply f (a : as)
    unapply f as = (f, as)

reduceATF :: ATFRules -> Int -> Id -> TISort -> [IType] -> Maybe IType
reduceATF rules@(ATFRules _ symt _) fuel atfId
          (TIatf { atf_class_id = clsId
                 , atf_param_idxs = pIdxs
                 , atf_target_idx = tIdx })
          args = do
    guard (fuel > 0)
    cls <- case findSClass symt (CTypeclass clsId) of
             Just c  -> Just c
             Nothing -> internalError ("ATFRules.reduceATF: no class: " ++
                                       ppReadable (atfId, clsId))
    outs <- resolveClass rules (fuel - 1) cls pIdxs [tIdx] args
    case outs of
      [out] -> Just out
      _     -> Nothing
reduceATF _ _ atfId _ _ =
    internalError ("ATFRules.reduceATF: not an ATF tycon: " ++ ppReadable atfId)

pickAt :: String -> [a] -> Int -> a
pickAt tag xs idx
  | idx >= 0, y : _ <- drop idx xs = y
  | otherwise = internalError ("ATFRules." ++ tag ++ ": index out of bounds: " ++ show idx)

pickIdxs :: String -> [a] -> [Int] -> [a]
pickIdxs tag xs = map (pickAt tag xs)

-- Resolve one class constraint at ground inputs: pick the unique
-- most-specific matching instance, bind its variables from the match and
-- from its context's fundeps, and return the ground-normalized outputs.
--
-- A resolution that succeeded is kept in the rule set, so a type that
-- occurs many times at a given depth is resolved once.  A failure is
-- not kept: it can also mean that the fuel ran out.
resolveClass :: ATFRules -> Int -> Class -> [Int] -> [Int] -> [IType]
             -> Maybe [IType]
resolveClass rules@(ATFRules _ symt memo) fuel cls0 inPos outPos ins
  | fuel <= 0 = Nothing
    -- An input that still holds an ATF is not in normal form, and a
    -- structural match on it could select a more general instance.
  | not (all iTypeAtfFree ins) = Nothing
  | otherwise = unsafeDupablePerformIO $ do
      m0 <- readIORef memo
      case M.lookup key (memoOuts m0) of
        Just outs -> return (Just outs)
        Nothing ->
          case resolveInsts rules fuel cls inPos outPos ins of
            Nothing -> return Nothing
            Just outs -> do
              -- force the types, so that the memo holds no thunk
              mapM_ (\ t -> t `seq` return ()) outs
              atomicModifyIORef' memo
                  (\ m -> (m { memoOuts = M.insert key outs (memoOuts m) }, ()))
              return (Just outs)
  where
    -- An instance context can hold the class record of an earlier symbol
    -- table.  The record of this table has all the instances, and with
    -- it the key names one set of instances.
    cls = fromMaybe cls0 (findSClass symt (name cls0))
    key = (name cls0, inPos, outPos, ins, fuel)

resolveInsts :: ATFRules -> Int -> Class -> [Int] -> [Int] -> [IType]
             -> Maybe [IType]
resolveInsts rules fuel cls inPos outPos ins = do
    let cands | isPreClass cls =
                    mkCands inPos outPos (preClassInsts cls inPos ins)
              | otherwise = classCands rules cls inPos outPos
        matches = [ c | c@(_, ipats, _, _, ks) <- cands
                      , Just b <- [matchMany ipats ins M.empty]
                      , kindsAgree ks b ]
    (_, ipats, opats, ctx, _) <- pickMostSpecific matches
    binds0 <- matchMany ipats ins M.empty
    b      <- solveCtx rules (fuel - 1) binds0 ctx
    mapM (groundNorm rules (fuel - 1) . tSubstBatch b) opats

-- Instances as patterns at the input and at the output positions.
mkCands :: [Int] -> [Int] -> [Inst] -> [Cand]
mkCands inPos outPos insts =
    [ (n, pickIdxs "resolveClass.in" argPats inPos,
       pickIdxs "resolveClass.out" argPats outPos,
       map removePredPositions ctx, tvKinds h)
    | (n, Inst _ _ h@(ctx :=> IsIn _ cargs) _) <- zip [0 :: Int ..] insts
    , let argPats = map cvtType cargs ]

-- The declared instances of a class as patterns, built once for a rule
-- set.  Built for every resolution, they would cost time in proportion
-- to the number of instances times the number of resolutions.
classCands :: ATFRules -> Class -> [Int] -> [Int] -> [Cand]
classCands (ATFRules _ _ memo) cls inPos outPos = unsafeDupablePerformIO $ do
    m0 <- readIORef memo
    case M.lookup key (memoCands m0) of
      Just cs -> return cs
      Nothing -> do
        let cs = mkCands inPos outPos (getInsts cls)
        atomicModifyIORef' memo
            (\ m -> (m { memoCands = M.insert key cs (memoCands m) }, ()))
        return cs
  where key = (name cls, inPos, outPos)

-- The numeric pre-classes (Add, Mul, Div, Log, Max, Min, NumEq) generate
-- equations on demand through StdPrel's genInsts clauses.
preClassInsts :: Class -> [Int] -> [IType] -> [Inst]
preClassInsts cls inPos ins
  | name cls == CTypeclass idDiv
  , Just (ITNum 0) <- lookup 1 inArgs = []
  | otherwise = genInsts cls [] Nothing (IsIn cls qargs)
  where
    inArgs = zip inPos ins
    qargs = [ maybe (TVar v) uncvtType (lookup i inArgs)
            | (i, v) <- zip [0 ..] (csig cls) ]

-- An instance that matched: its number, its patterns at the input and
-- at the output positions, its context, and the kinds of its variables.
type Cand = (Int, [IType], [IType], [Pred], M.Map Id IKind)

pickMostSpecific :: [Cand] -> Maybe Cand
pickMostSpecific matches =
    case [ m | m@(n, ipats, _, _, _) <- matches
             , all (\ (n', ipats', _, _, _) ->
                        n == n' || generalizes ipats' ipats) matches ] of
      [m] -> Just m
      _   -> Nothing
  where
    generalizes ps qs = isJust (matchMany ps qs M.empty)

-- The patterns are untyped, so a match also has to be tested for kinds:
-- with g of the kind * -> *, the head g a does not apply to UInt 8,
-- because UInt has the kind # -> *.  The typechecker's match makes this
-- test at every variable it binds.
kindsAgree :: M.Map Id IKind -> M.Map Id IType -> Bool
kindsAgree ks b =
    and [ k == k' | (v, t) <- M.toList b
                  , Just k <- [M.lookup v ks]
                  , Just k' <- [groundKind t] ]

-- The kind of a ground type, read along the application.
groundKind :: IType -> Maybe IKind
groundKind (ITCon _ k _) = Just k
groundKind (ITNum _) = Just IKNum
groundKind (ITStr _) = Just IKStr
groundKind (ITAp f _) = case groundKind f of
                          Just (IKFun _ k) -> Just k
                          _ -> Nothing
groundKind _ = Nothing

-- The kinds of the type variables of an instance.  A variable without a
-- ground kind is left out, and then not tested.
tvKinds :: Qual Pred -> M.Map Id IKind
tvKinds h = M.fromList [ (i, k') | TyVar i _ k <- tv h, Just k' <- [ikind k] ]
  where ikind KStar = Just IKStar
        ikind KNum = Just IKNum
        ikind KStr = Just IKStr
        ikind (Kfun k1 k2) = IKFun <$> ikind k1 <*> ikind k2
        ikind (KVar _) = Nothing

-- Solve the instance context for any remaining type variables via
-- functional dependencies, and verify that every predicate in the
-- context holds at the resulting ground types.  Any context predicate
-- left ungrounded or unprovable by matching returns Nothing so callers
-- fall back to solverReduce.
solveCtx :: ATFRules -> Int -> M.Map Id IType -> [Pred]
         -> Maybe (M.Map Id IType)
solveCtx rules@(ATFRules _ symt _) fuel binds0 ctx = do
    guard (fuel > 0)
    let curClass c = case findSClass symt (name c) of
                   Just c' | name c' == name c -> c'
                   _ -> c
        pats = [ (curClass c, map cvtType ts) | IsIn c ts <- ctx ]
    loop fuel binds0 pats
  where
    loop _ b [] = Just b
    loop f b pending = do
        guard (f > 0)
        (b', progress, rest) <- foldM (step f) (b, False, []) pending
        case (rest, progress) of
          ([], _)        -> Just b'
          (_ : _, True)  -> loop (f - 1) b' (reverse rest)
          (_ : _, False) -> Nothing

    normGround f t
      | iTypeAtfFree t = Just t
      | otherwise      = groundNorm rules (f - 1) t

    step f (b, progress, rest) (c, ts) = do
        let ts0 = map (tSubstBatch b) ts
        ts' <- mapM (\ t -> if isGround t then normGround f t else Just t) ts0
        if all isGround ts'
          then do
            checkGroundPred rules (f - 1) c ts'
            Just (b, progress, rest)
          else case trySolve f c ts' of
                 Nothing ->
                   Just (b, progress, (c, ts') : rest)
                 Just mb -> do
                   (b', done) <- mb
                   let bNew = b' `M.union` b
                       rest' | done      = rest
                             | otherwise = (c, ts') : rest
                   Just (bNew, True, rest')

    trySolve f c ts'
      | allowIncoherent c == Just True =
          let gndFlags   = map isGround ts'
              inPos      = [ i | (i, True)  <- zip [0..] gndFlags ]
              outPos     = [ i | (i, False) <- zip [0..] gndFlags ]
              determined = any (\ bs -> and [ g | (False, g) <- zip bs gndFlags ])
                               (funDeps c)
          in if null outPos || not determined
             then Nothing
             else Just $ do
                    outs <- resolveClass rules (f - 1) c inPos outPos
                                         (pickIdxs "solveCtx.in" ts' inPos)
                    b' <- matchMany (pickIdxs "solveCtx.out" ts' outPos) outs M.empty
                    let done = all isGround (map (tSubstBatch b') ts')
                    return (b', done)
      | otherwise =
          case [ bs | bs <- funDeps c
                    , all isGround (sel (map not bs) ts')
                    , not (all isGround (sel bs ts')) ] of
            [] -> Nothing
            (bs : _) ->
                let inPos  = [ i | (i, False) <- zip [0..] bs ]
                    outPos = [ i | (i, True)  <- zip [0..] bs ]
                in Just $ do
                     outs <- resolveClass rules (f - 1) c inPos outPos
                                          (pickIdxs "solveCtx.in" ts' inPos)
                     b' <- matchMany (pickIdxs "solveCtx.out" ts' outPos) outs M.empty
                     let done = (isPreClass c || length (funDeps c) == 1) &&
                                all isGround (map (tSubstBatch b') ts')
                     return (b', done)

    sel flags xs = [ x | (True, x) <- zip flags xs ]

-- Verify a ground, ATF-free class predicate.  For coherent classes with
-- functional dependencies, every fundep's selected clause must produce
-- the predicate's determined types (ordered-clause coherence); for
-- numeric pre-classes, classes without fundeps, and incoherent classes
-- (where output conflicts skip to less specific instances), matching all
-- positions checks both head selection and recursive instance contexts.
checkGroundPred :: ATFRules -> Int -> Class -> [IType] -> Maybe ()
checkGroundPred rules fuel cls ts
  | fuel <= 0 = Nothing
  | isPreClass cls || allowIncoherent cls == Just True || null (funDeps cls) = do
      _ <- resolveClass rules fuel cls [0 .. length ts - 1] [] ts
      Just ()
  | otherwise =
      mapM_ checkFD (funDeps cls)
  where
    checkFD bs = do
      let inPos  = [ i | (i, False) <- zip [0..] bs ]
          outPos = [ i | (i, True)  <- zip [0..] bs ]
      outs <- resolveClass rules fuel cls inPos outPos
                           (pickIdxs "checkGroundPred.in" ts inPos)
      guard (outs == pickIdxs "checkGroundPred.out" ts outPos)

matchPat :: IType -> IType -> M.Map Id IType -> Maybe (M.Map Id IType)
matchPat (ITVar v) t m =
    case M.lookup v m of
      Nothing -> Just (M.insert v t m)
      Just t' -> if t == t' then Just m else Nothing
matchPat (ITAp pf pa) (ITAp f a) m = matchPat pf f m >>= matchPat pa a
matchPat (ITCon i _ _) (ITCon i' _ _) m = if i == i' then Just m else Nothing
matchPat (ITNum n) (ITNum n') m = if n == n' then Just m else Nothing
matchPat (ITStr s) (ITStr s') m = if s == s' then Just m else Nothing
matchPat _ _ _ = Nothing

matchMany :: [IType] -> [IType] -> M.Map Id IType -> Maybe (M.Map Id IType)
matchMany ps ts m
  | length ps == length ts = foldM (\ m' (p, t) -> matchPat p t m') m
                                   (zip ps ts)
  | otherwise = Nothing

-- Fully normalize a ground type: reduce ATF applications innermost-first
-- and rebuild through the ITAp smart constructor, which folds primitive
-- numeric/string type functions as their arguments become literals.
groundNorm :: ATFRules -> Int -> IType -> Maybe IType
groundNorm rules fuel t0 = do
    guard (fuel > 0)
    case t0 of
      ITVar _        -> Nothing
      ITForAll _ _ _ -> Nothing
      ITCon _ _ _    -> Just t0
      ITNum _        -> Just t0
      ITStr _        -> Just t0
      ITAp _ _
        | iTypeAtfFree t0 ->
            if isGround t0 then Just t0 else Nothing
        | otherwise ->
            case unapply t0 [] of
              (ITCon atfId _ so@(TIatf { atf_param_idxs = pIdxs }), as)
                | (as1, rest) <- splitAt (length pIdxs) as
                , length as1 == length pIdxs -> do
                    as1' <- mapM (groundNorm rules (fuel - 1)) as1
                    hd <- reduceATF rules (fuel - 1) atfId so as1'
                    if null rest
                      then Just hd
                      else groundNorm rules (fuel - 1) (foldl' ITAp hd rest)
              (f, as) -> do
                    as' <- mapM (groundNorm rules (fuel - 1)) as
                    Just (foldl' ITAp f as')
  where
    unapply (ITAp f a) as = unapply f (a : as)
    unapply f as = (f, as)

-- A ground type has no type variable and no quantifier.  Types are
-- shared graphs, so the walk keeps the set of the nodes it has seen and
-- visits each of them once.
isGround :: IType -> Bool
isGround t0 = isJust (go IS.empty t0)
  where
    go _ (ITVar _) = Nothing
    go _ (ITForAll _ _ _) = Nothing
    go seen t@(ITAp f a)
      | IS.member u seen = Just seen
      | otherwise = go (IS.insert u seen) f >>= \ seen' -> go seen' a
      where u = iTypeNodeId t
    go seen _ = Just seen

uncvtType :: IType -> Type
uncvtType (ITNum n) = TCon (TyNum n noPosition)
uncvtType (ITStr s) = TCon (TyStr s noPosition)
uncvtType (ITCon i k s) = TCon (TyCon i (Just (uncvtK k)) s)
uncvtType (ITAp f a) = TAp (uncvtType f) (uncvtType a)
uncvtType t =
    internalError ("ATFRules.uncvtType: not ground: " ++ ppReadable t)

uncvtK :: IKind -> Kind
uncvtK IKStar = KStar
uncvtK IKNum = KNum
uncvtK IKStr = KStr
uncvtK (IKFun k1 k2) = Kfun (uncvtK k1) (uncvtK k2)

cvtType :: Type -> IType
cvtType = cvt . expandSyn
  where
    cvt (TVar (TyVar i _ _)) = ITVar i
    cvt (TCon (TyCon i (Just k) s)) = ITCon i (cvtK k) s
    cvt (TCon (TyNum n _)) = ITNum n
    cvt (TCon (TyStr s _)) = ITStr s
    cvt (TAp t1 t2) = ITAp (cvt t1) (cvt t2)
    cvt t = internalError ("ATFRules.cvtType: " ++ ppReadable t)
    cvtK KStar = IKStar
    cvtK KNum = IKNum
    cvtK KStr = IKStr
    cvtK (Kfun k1 k2) = IKFun (cvtK k1) (cvtK k2)
    cvtK k = internalError ("ATFRules.cvtType: kind: " ++ ppReadable k)
