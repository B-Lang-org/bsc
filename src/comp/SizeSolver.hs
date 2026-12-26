{-# LANGUAGE CPP, RankNTypes #-}
module SizeSolver (
    SizeConstraint(..),
    SizeCheckResult(..),
    checkSizeProvisos,
    checkSizeComparison,
    findDefaultSizeParams,
    collectPosHardwareWidths,
    evalITypeExact
) where

#if defined(__GLASGOW_HASKELL__) && (__GLASGOW_HASKELL__ >= 804)
import Prelude hiding ((<>))
#endif

import Control.Monad(foldM)
import qualified Data.List as L
import qualified Data.Map.Strict as M

import ASize(ASize(..), isConcreteSize)
import ASyntax(ASPackage(..), AType(..), ADef(..))
import ASyntaxUtil(findATypes, aTypeSizes)
import Flags(Flags, SATFlag(..), satBackend)
import Id(Id, getIdBaseString)
import ISyntaxUtil(iTAdd, iTMul, iTDiv, iTLog, iTMax, iTMin)
import IType(IType(..))
import PreIds(idAdd, idMul, idDiv, idLog, idMax, idMin, idNumEq,
              idTAdd, idTSub, idTMul, idTDiv, idTLog, idTExp, idTMax, idTMin,
              idInout_)
import Prim(PrimOp(..))
import qualified STP as S
import qualified Yices as Y

-- Symbolic numeric constraints over KNum variables (each variable >= 0).
data SizeConstraint
    = SCProviso Id [IType]
    | SCGe IType IType
    | SCGt IType IType
    | SCEq IType IType
    | SCNeq IType IType
    deriving (Eq, Show)

data SizeCheckResult
    = SCSat
    | SCUnsat
    | SCUnknown
    deriving (Eq, Show)

-- Bit-vector width used for exact non-negative KNum SMT queries.
bvWidth :: Integer
bvWidth = 32

maxWitnessVal :: Integer
maxWitnessVal = (2 ^ (30 :: Int)) - 1

-- -------------------------
-- Pure concrete evaluator (exact over non-negative Integers)

ceilLog2 :: Integer -> Integer
ceilLog2 n
    | n <= 1    = 0
    | otherwise = bitLen (n - 1)
  where
    bitLen 0 = 0
    bitLen k = 1 + bitLen (k `div` 2)

evalITypeExact :: M.Map Id Integer -> IType -> Maybe Integer
evalITypeExact env = go
  where
    go (ITNum n) | n >= 0 = Just n
                 | otherwise = Nothing
    go (ITVar v) = do
        val <- M.lookup v env
        if val >= 0 then Just val else Nothing
    go (ITAp (ITAp (ITCon op _ _) a) b)
        | op == idTAdd = (+) <$> go a <*> go b
        | op == idTSub = do
            va <- go a; vb <- go b
            if va >= vb then Just (va - vb) else Nothing
        | op == idTMul = (*) <$> go a <*> go b
        | op == idTDiv = do
            va <- go a; vb <- go b
            if vb >= 1 then Just ((va + vb - 1) `div` vb) else Nothing
        | op == idTMax = max <$> go a <*> go b
        | op == idTMin = min <$> go a <*> go b
    go (ITAp (ITCon op _ _) a)
        | op == idTLog = do
            va <- go a
            if va >= 1 then Just (ceilLog2 va) else Nothing
        | op == idTExp = do
            va <- go a
            if va >= 0 && va <= 60 then Just (2 ^ va) else Nothing
    go _ = Nothing

checkConstraintExact :: M.Map Id Integer -> SizeConstraint -> Bool
checkConstraintExact env c =
    case c of
      SCProviso cid [a, b, r]
          | cid == idAdd -> eq3 (+) a b r
          | cid == idMul -> eq3 (*) a b r
          | cid == idMax -> eq3 max a b r
          | cid == idMin -> eq3 min a b r
          | cid == idDiv -> fromJustBool $ do
              va <- evalITypeExact env a
              vb <- evalITypeExact env b
              vr <- evalITypeExact env r
              return (vb >= 1 && ((va + vb - 1) `div` vb) == vr)
      SCProviso cid [a, r]
          | cid == idLog -> fromJustBool $ do
              va <- evalITypeExact env a
              vr <- evalITypeExact env r
              return (va >= 1 && ceilLog2 va == vr)
          | cid == idNumEq -> eq2 (==) a r
      SCGe a b  -> eq2 (>=) a b
      SCGt a b  -> eq2 (>)  a b
      SCEq a b  -> eq2 (==) a b
      SCNeq a b -> eq2 (/=) a b
      _         -> True
  where
    fromJustBool = maybe False id
    eq2 op a b = fromJustBool $ op <$> evalITypeExact env a <*> evalITypeExact env b
    eq3 op a b r = fromJustBool $ do
        va <- evalITypeExact env a
        vb <- evalITypeExact env b
        vr <- evalITypeExact env r
        return (op va vb == vr)

checkAllExact :: M.Map Id Integer -> [SizeConstraint] -> Bool
checkAllExact env = all (checkConstraintExact env)

-- -------------------------
-- Generic Yices / STP bit-vector backend

data SolverOps e = SolverOps
    { sMkConst  :: Integer -> Integer -> IO e
    , sMkVar    :: String -> Integer -> IO e
    , sAssert   :: e -> IO ()
    , sPush     :: IO ()
    , sPop      :: IO ()
    , sCheckSat :: IO (Maybe Bool)
    , sAnd      :: e -> e -> IO e
    , sOr       :: e -> e -> IO e
    , sNot      :: e -> IO e
    , sIte      :: e -> e -> e -> IO e
    , sEq       :: e -> e -> IO e
    , sAdd      :: Integer -> e -> e -> IO e
    , sSub      :: Integer -> e -> e -> IO e
    , sMul      :: Integer -> e -> e -> IO e
    , sShl32    :: e -> e -> IO e
    , sGe       :: e -> e -> IO e
    , sGt       :: e -> e -> IO e
    , sLe       :: e -> e -> IO e
    , sLt       :: e -> e -> IO e
    , sZExt64   :: e -> IO e
    , sLo32     :: e -> IO e
    , sHi32     :: e -> IO e
    }

mkYicesOps :: IO (SolverOps Y.Expr)
mkYicesOps = do
    ctx <- Y.mkContext
    ty32 <- Y.mkBitVectorType (fromInteger bvWidth)
    ty64 <- Y.mkBitVectorType (fromInteger (bvWidth * 2))
    let mkVar _ w = Y.mkUninterpretedTerm (if w == bvWidth then ty32 else ty64)
    return SolverOps
        { sMkConst  = \w v -> Y.mkBVConstantFromInteger (fromInteger w) v
        , sMkVar    = mkVar
        , sAssert   = Y.assert ctx
        , sPush     = Y.ctxPush ctx
        , sPop      = Y.ctxPop ctx
        , sCheckSat = do
            st <- Y.ctxStatus ctx
            return $ case st of
                       Y.Satisfiable   -> Just True
                       Y.Unsatisfiable -> Just False
                       _               -> Nothing
        , sAnd      = Y.mkAnd2
        , sOr       = Y.mkOr2
        , sNot      = Y.mkNot
        , sIte      = Y.mkIte
        , sEq       = Y.mkBVEq
        , sAdd      = \_ -> Y.mkBVAdd
        , sSub      = \_ -> Y.mkBVSub
        , sMul      = \_ -> Y.mkBVMul
        , sShl32    = Y.mkBVShiftLeft
        , sGe       = Y.mkBVGe
        , sGt       = Y.mkBVGt
        , sLe       = Y.mkBVLe
        , sLt       = Y.mkBVLt
        , sZExt64   = \e -> Y.mkBVZeroExtend e (fromInteger bvWidth)
        , sLo32     = \e -> Y.mkBVExtract e 0 (fromInteger (bvWidth - 1))
        , sHi32     = \e -> Y.mkBVExtract e (fromInteger bvWidth) (fromInteger (2 * bvWidth - 1))
        }

mkSTPOps :: IO (SolverOps S.Expr)
mkSTPOps = do
    ctx <- S.mkContext
    ty32 <- S.mkBitVectorType ctx (fromInteger bvWidth)
    ty64 <- S.mkBitVectorType ctx (fromInteger (bvWidth * 2))
    zero32 <- S.mkBVConstantFromInteger ctx bvWidth 0
    falseE <- S.mkFalse ctx
    let mkVar nm w = S.mkVar ctx nm (if w == bvWidth then ty32 else ty64)
    return SolverOps
        { sMkConst  = S.mkBVConstantFromInteger ctx
        , sMkVar    = mkVar
        , sAssert   = S.assert ctx
        , sPush     = S.ctxPush ctx
        , sPop      = S.ctxPop ctx
        , sCheckSat = do
            res <- S.query ctx falseE
            return $ case res of
                       S.Invalid -> Just True
                       S.Valid   -> Just False
                       _         -> Nothing
        , sAnd      = S.mkAnd ctx
        , sOr       = S.mkOr ctx
        , sNot      = S.mkNot ctx
        , sIte      = S.mkIte ctx
        , sEq       = S.mkEq ctx
        , sAdd      = \w -> S.mkBVAdd ctx (fromInteger w)
        , sSub      = \w -> S.mkBVSub ctx (fromInteger w)
        , sMul      = \w -> S.mkBVMul ctx (fromInteger w)
        , sShl32    = S.mkBVShiftLeftExpr ctx (fromInteger bvWidth)
        , sGe       = S.mkBVGe ctx
        , sGt       = S.mkBVGt ctx
        , sLe       = S.mkBVLe ctx
        , sLt       = S.mkBVLt ctx
        , sZExt64   = S.mkBVConcat ctx zero32
        , sLo32     = S.mkBVExtract ctx 0 (fromInteger (bvWidth - 1))
        , sHi32     = S.mkBVExtract ctx (fromInteger bvWidth) (fromInteger (2 * bvWidth - 1))
        }

-- -------------------------
-- Encoding ITypes and SizeConstraints into SolverOps

data EncState e = EncState
    { esVars :: M.Map IType e
    , esNext :: Int
    }

freshVar :: SolverOps e -> EncState e -> String -> Integer -> IO (e, EncState e)
freshVar ops st pfx w = do
    let n = esNext st
    v <- sMkVar ops (pfx ++ "_" ++ show n) w
    return (v, st { esNext = n + 1 })

getTermVar :: SolverOps e -> EncState e -> IType -> IO (e, EncState e)
getTermVar ops st t =
    case M.lookup t (esVars st) of
      Just e  -> return (e, st)
      Nothing -> do
          let pfx = case t of
                      ITVar i -> "sz_" ++ getIdBaseString i
                      _       -> "sz_u"
          (v, st') <- freshVar ops st pfx bvWidth
          return (v, st' { esVars = M.insert t v (esVars st') })

-- Returns Nothing if a literal does not fit in the BV32 range.
encodeIType :: SolverOps e -> EncState e -> IType -> IO (Maybe (e, [e], EncState e))
encodeIType ops st0 = go st0
  where
    limit = (2 :: Integer) ^ (31 :: Int)
    go st (ITNum n)
        | n >= 0 && n < limit = do
            c <- sMkConst ops bvWidth n
            return (Just (c, [], st))
        | otherwise = return Nothing
    go st t@(ITVar _) = do
        (v, st') <- getTermVar ops st t
        return (Just (v, [], st'))
    go st (ITAp (ITAp (ITCon op _ _) a) b)
        | op == idTAdd = do
            ma <- go st a
            case ma of
              Nothing -> return Nothing
              Just (ea, as1, st1) -> do
                mb <- go st1 b
                case mb of
                  Nothing -> return Nothing
                  Just (eb, as2, st2) -> do
                    res <- sAdd ops bvWidth ea eb
                    noOv <- sGe ops res ea
                    return (Just (res, noOv : as1 ++ as2, st2))
        | op == idTSub = do
            ma <- go st a
            case ma of
              Nothing -> return Nothing
              Just (ea, as1, st1) -> do
                mb <- go st1 b
                case mb of
                  Nothing -> return Nothing
                  Just (eb, as2, st2) -> do
                    noUn <- sGe ops ea eb
                    res <- sSub ops bvWidth ea eb
                    return (Just (res, noUn : as1 ++ as2, st2))
        | op == idTMul = do
            ma <- go st a
            case ma of
              Nothing -> return Nothing
              Just (ea, as1, st1) -> do
                mb <- go st1 b
                case mb of
                  Nothing -> return Nothing
                  Just (eb, as2, st2) -> do
                    ea64 <- sZExt64 ops ea
                    eb64 <- sZExt64 ops eb
                    p64 <- sMul ops (bvWidth * 2) ea64 eb64
                    hi <- sHi32 ops p64
                    lo <- sLo32 ops p64
                    z32 <- sMkConst ops bvWidth 0
                    noOv <- sEq ops hi z32
                    return (Just (lo, noOv : as1 ++ as2, st2))
        | op == idTDiv = do
            ma <- go st a
            case ma of
              Nothing -> return Nothing
              Just (ea, as1, st1) -> do
                mb <- go st1 b
                case mb of
                  Nothing -> return Nothing
                  Just (eb, as2, st2) -> do
                    (q, st3) <- freshVar ops st2 "div_q" bvWidth
                    z32 <- sMkConst ops bvWidth 0
                    one32 <- sMkConst ops bvWidth 1
                    one64 <- sMkConst ops (bvWidth * 2) 1
                    bPos <- sGe ops eb one32
                    aZero <- sEq ops ea z32
                    qZero <- sEq ops q z32
                    -- For a > 0: q >= 1 && b*(q-1) < a <= b*q (in 64 bits, no overflow)
                    ea64 <- sZExt64 ops ea
                    eb64 <- sZExt64 ops eb
                    q64 <- sZExt64 ops q
                    qPos <- sGe ops q one32
                    qm1 <- sSub ops (bvWidth * 2) q64 one64
                    loProd <- sMul ops (bvWidth * 2) eb64 qm1
                    hiProd <- sMul ops (bvWidth * 2) eb64 q64
                    cLo <- sLt ops loProd ea64
                    cHi <- sLe ops ea64 hiProd
                    nzCase <- sAnd ops qPos =<< sAnd ops cLo cHi
                    defQ <- sIte ops aZero qZero nzCase
                    return (Just (q, bPos : defQ : as1 ++ as2, st3))
        | op == idTMax = do
            ma <- go st a
            case ma of
              Nothing -> return Nothing
              Just (ea, as1, st1) -> do
                mb <- go st1 b
                case mb of
                  Nothing -> return Nothing
                  Just (eb, as2, st2) -> do
                    ge <- sGe ops ea eb
                    res <- sIte ops ge ea eb
                    return (Just (res, as1 ++ as2, st2))
        | op == idTMin = do
            ma <- go st a
            case ma of
              Nothing -> return Nothing
              Just (ea, as1, st1) -> do
                mb <- go st1 b
                case mb of
                  Nothing -> return Nothing
                  Just (eb, as2, st2) -> do
                    le <- sLe ops ea eb
                    res <- sIte ops le ea eb
                    return (Just (res, as1 ++ as2, st2))
    go st (ITAp (ITCon op _ _) a)
        | op == idTLog = do
            ma <- go st a
            case ma of
              Nothing -> return Nothing
              Just (ea, as1, st1) -> do
                (v, st2) <- freshVar ops st1 "log_v" bvWidth
                z32 <- sMkConst ops bvWidth 0
                one32 <- sMkConst ops bvWidth 1
                c31 <- sMkConst ops bvWidth 31
                aPos <- sGe ops ea one32
                vBound <- sLe ops v c31
                aIsOne <- sEq ops ea one32
                vIsZero <- sEq ops v z32
                -- For a > 1: v >= 1 && (1 << (v-1)) < a && (v == 31 || a <= (1 << v))
                vPos <- sGe ops v one32
                vm1 <- sSub ops bvWidth v one32
                shLo <- sShl32 ops one32 vm1
                shHi <- sShl32 ops one32 v
                cLo <- sLt ops shLo ea
                vIs31 <- sEq ops v c31
                cHiLe <- sLe ops ea shHi
                cHi <- sOr ops vIs31 cHiLe
                nzCase <- sAnd ops vPos =<< sAnd ops cLo cHi
                defV <- sIte ops aIsOne vIsZero nzCase
                return (Just (v, aPos : vBound : defV : as1, st2))
        | op == idTExp = do
            ma <- go st a
            case ma of
              Nothing -> return Nothing
              Just (ea, as1, st1) -> do
                one32 <- sMkConst ops bvWidth 1
                c31 <- sMkConst ops bvWidth 31
                inRange <- sLe ops ea c31
                res <- sShl32 ops one32 ea
                return (Just (res, inRange : as1, st1))
    go st t = do
        (v, st') <- getTermVar ops st t
        return (Just (v, [], st'))

encodeConstraint :: SolverOps e -> EncState e -> SizeConstraint -> IO (Maybe ([e], EncState e))
encodeConstraint ops st c =
    case c of
      SCProviso cid [a, b, r]
          | cid == idAdd -> encodeRel (sEq ops) (ITAp (ITAp iTAdd a) b) r
          | cid == idMul -> encodeRel (sEq ops) (ITAp (ITAp iTMul a) b) r
          | cid == idDiv -> encodeRel (sEq ops) (ITAp (ITAp iTDiv a) b) r
          | cid == idMax -> encodeRel (sEq ops) (ITAp (ITAp iTMax a) b) r
          | cid == idMin -> encodeRel (sEq ops) (ITAp (ITAp iTMin a) b) r
      SCProviso cid [a, r]
          | cid == idLog   -> encodeRel (sEq ops) (ITAp iTLog a) r
          | cid == idNumEq -> encodeRel (sEq ops) a r
      SCGe a b  -> encodeRel (sGe ops) a b
      SCGt a b  -> encodeRel (sGt ops) a b
      SCEq a b  -> encodeRel (sEq ops) a b
      SCNeq a b -> encodeRel (\x y -> sNot ops =<< sEq ops x y) a b
      _         -> return (Just ([], st))
  where
    encodeRel rel a b = do
        ma <- encodeIType ops st a
        case ma of
          Nothing -> return Nothing
          Just (ea, as1, st1) -> do
            mb <- encodeIType ops st1 b
            case mb of
              Nothing -> return Nothing
              Just (eb, as2, st2) -> do
                r <- rel ea eb
                return (Just (r : as1 ++ as2, st2))

encodeConstraints :: SolverOps e -> EncState e -> [SizeConstraint] -> IO (Maybe ([e], EncState e))
encodeConstraints ops st0 = foldM step (Just ([], st0))
  where
    step Nothing _ = return Nothing
    step (Just (acc, st)) c = do
        mc <- encodeConstraint ops st c
        case mc of
          Nothing        -> return Nothing
          Just (es, st') -> return (Just (acc ++ es, st'))

withSolver :: Flags -> (forall e. SolverOps e -> IO a) -> IO a
withSolver flags k =
    case satBackend flags of
      SAT_STP   -> mkSTPOps >>= k
      SAT_Yices -> mkYicesOps >>= k

-- -------------------------
-- Public queries

-- Check whether a set of numeric constraints is satisfiable.
checkSizeProvisos :: Flags -> [SizeConstraint] -> IO SizeCheckResult
checkSizeProvisos _ [] = return SCSat
checkSizeProvisos flags cs =
    withSolver flags $ \ops -> do
        menc <- encodeConstraints ops (EncState M.empty 0) cs
        case menc of
          Nothing -> return SCUnknown
          Just (es, _) -> do
              mapM_ (sAssert ops) es
              res <- sCheckSat ops
              return $ case res of
                         Just True  -> SCSat
                         Just False -> SCUnsat
                         Nothing    -> SCUnknown

-- Check whether `assumps` implies `s1 `op` s2` (returns Just True / Just False)
-- or whether both outcomes remain possible (Nothing).
checkSizeComparison :: Flags -> [SizeConstraint] -> PrimOp -> IType -> IType -> IO (Maybe Bool)
checkSizeComparison flags assumps op t1 t2 =
    case mkCmp of
      Nothing -> return Nothing
      Just (posC, negC) ->
          withSolver flags $ \ops -> do
              menc <- encodeConstraints ops (EncState M.empty 0) assumps
              case menc of
                Nothing -> return Nothing
                Just (baseEs, st1) -> do
                    mapM_ (sAssert ops) baseEs
                    let testOne c = do
                            sPush ops
                            mc <- encodeConstraint ops st1 c
                            res <- case mc of
                                     Nothing -> return Nothing
                                     Just (es, _) -> do
                                         mapM_ (sAssert ops) es
                                         sCheckSat ops
                            sPop ops
                            return res
                    rNeg <- testOne negC
                    case rNeg of
                      Just False -> return (Just True)
                      _ -> do
                          rPos <- testOne posC
                          case rPos of
                            Just False -> return (Just False)
                            _          -> return Nothing
  where
    mkCmp = case op of
              PrimIntegerEQ -> Just (SCEq t1 t2,  SCNeq t1 t2)
              PrimIntegerLE -> Just (SCGe t2 t1,  SCGt t1 t2)
              PrimIntegerLT -> Just (SCGt t2 t1,  SCGe t1 t2)
              _             -> Nothing

-- Collect all symbolic hardware bit/inout widths in an ASPackage that must be
-- >= 1 for valid Verilog-2001 default parameter ranges `[w - 1 : 0]`.
collectPosHardwareWidths :: ASPackage -> [ASize]
collectPosHardwareWidths aspkg =
    L.nub $
      [ sz | t <- allTypes, sz <- aTypeSizes t, not (isConcreteSize sz) ] ++
      [ sz | (_, t) <- aspkg_inputs aspkg, sz <- aTypeSizes t, not (isConcreteSize sz) ] ++
      [ sz | (_, t) <- aspkg_outputs aspkg, sz <- aTypeSizes t, not (isConcreteSize sz) ] ++
      [ sz | (_, t) <- aspkg_inouts aspkg, sz <- aTypeSizes t, not (isConcreteSize sz) ] ++
      [ sz | (_, t) <- aspkg_state_outputs aspkg, sz <- aTypeSizes t, not (isConcreteSize sz) ] ++
      [ sz | ADef _ t _ _ <- aspkg_values aspkg, sz <- aTypeSizes t, not (isConcreteSize sz) ] ++
      [ sz | ADef _ t _ _ <- aspkg_inout_values aspkg, sz <- aTypeSizes t, not (isConcreteSize sz) ]
  where
    allTypes = concatMap (findATypes (:[])) (aspkg_state_instances aspkg) ++
               concatMap (findATypes (:[])) (aspkg_values aspkg) ++
               concatMap (findATypes (:[])) (aspkg_inout_values aspkg) ++
               [ ATAbstract idInout_ [sz] | (_, ATAbstract i [sz]) <- aspkg_inouts aspkg, i == idInout_ ]

-- Find minimal admissible concrete default values for Verilog size parameters.
-- Returns Left reason if no valid concrete assignment exists.
findDefaultSizeParams :: Flags -> [Id] -> [SizeConstraint] -> [ASize] -> IO (Either String (M.Map Id Integer))
findDefaultSizeParams _ [] _ _ = return (Right M.empty)
findDefaultSizeParams flags sizeParams provisos posWidths = do
    let posCs = [ SCGe (aSizeToIType sz) (ITNum 1) | sz <- posWidths ]
        baseCs = provisos ++ posCs
        posParamCs = [ SCGe (ITVar p) (ITNum 1) | p <- sizeParams ]
    -- Fast concrete search first (prefers all parameters >= 1, starting from 1)
    case fastWitnessSearch sizeParams (baseCs ++ posParamCs) of
      Just m  -> return (Right m)
      Nothing -> case fastWitnessSearch sizeParams baseCs of
        Just m  -> return (Right m)
        Nothing -> smtWitnessSearch flags sizeParams baseCs posParamCs

collectConsts :: [SizeConstraint] -> [Integer]
collectConsts = L.nub . concatMap goC
  where
    goC (SCProviso _ ts) = concatMap goT ts
    goC (SCGe a b)       = goT a ++ goT b
    goC (SCGt a b)       = goT a ++ goT b
    goC (SCEq a b)       = goT a ++ goT b
    goC (SCNeq a b)      = goT a ++ goT b
    goT (ITNum n) | n >= 0 && n <= 4096 = [n]
    goT (ITAp f a) = goT f ++ goT a
    goT _ = []

fastWitnessSearch :: [Id] -> [SizeConstraint] -> Maybe (M.Map Id Integer)
fastWitnessSearch sizeParams cs
    | length sizeParams > 3 = Nothing
    | otherwise = L.find (`checkAllExact` cs) envs
  where
    csConsts = collectConsts cs
    cands = take 20 $ L.nub $
              [1, 2, 3, 4, 5, 6, 8, 9, 12, 16, 32] ++
              concatMap (\c -> filter (>= 1) [c, c + 1, 2 * c]) csConsts ++
              [0]
    envs = [ M.fromList (zip sizeParams tuple) | tuple <- tuples (length sizeParams) cands ]
    tuples 0 _  = [[]]
    tuples k xs = [ x : rest | x <- xs, rest <- tuples (k - 1) xs ]

smtWitnessSearch :: Flags -> [Id] -> [SizeConstraint] -> [SizeConstraint]
                 -> IO (Either String (M.Map Id Integer))
smtWitnessSearch flags sizeParams baseCs posParamCs = do
    -- Try preferring all parameters >= 1 first, then allow 0 if needed.
    res1 <- runSearch (baseCs ++ posParamCs) 1
    case res1 of
      Right m -> return (Right m)
      Left _  -> runSearch baseCs 0
  where
    runSearch cs minLo =
      withSolver flags $ \ops -> do
        -- Ensure every size param has a solver variable in the state
        st0 <- foldM (\st p -> snd <$> getTermVar ops st (ITVar p)) (EncState M.empty 0) sizeParams
        menc <- encodeConstraints ops st0 cs
        case menc of
          Nothing -> return (Left "size constraints contain constants outside the 32-bit solver range")
          Just (es, st1) -> do
              mapM_ (sAssert ops) es
              sat0 <- sCheckSat ops
              case sat0 of
                Just False -> return (Left "the module's numeric provisos and positive hardware width requirements have no valid solution")
                Nothing    -> return (Left "the SMT solver could not verify satisfiability of the module's numeric provisos")
                Just True  -> do
                    -- Binary search minimum valid value for each parameter in order
                    let solveOne acc p = do
                            let v = esVars st1 M.! ITVar p
                            val <- binSearch ops v minLo maxWitnessVal
                            vc <- sMkConst ops bvWidth val
                            sAssert ops =<< sEq ops v vc
                            return (M.insert p val acc)
                    env <- foldM solveOne M.empty sizeParams
                    if checkAllExact env cs
                      then return (Right env)
                      else return (Left "solver witness failed exact validation")

    binSearch ops v lo hi
        | lo >= hi  = return lo
        | otherwise = do
            let mid = lo + (hi - lo) `div` 2
            sPush ops
            mc <- sMkConst ops bvWidth mid
            sAssert ops =<< sLe ops v mc
            sat <- sCheckSat ops
            sPop ops
            if sat == Just True
              then binSearch ops v lo mid
              else binSearch ops v (mid + 1) hi
