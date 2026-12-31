{-# LANGUAGE RankNTypes #-}
module SizeSolver (
    SizeConstraint(..),
    SizeCheckResult(..),
    checkSizeProvisos,
    checkSizeComparison,
    checkSizeComparisonAnyVars,
    findDefaultSizeParams,
    collectPosHardwareWidths
) where

import Control.Monad(foldM)
import Data.List(sort)
import qualified Data.Map.Strict as M

import ASize(ASize(..), SizeConstraint(..), isConcreteSize, ceilLog2,
             checkAllExact)
import ASyntax(APackage(..), AAbstractInput(..), AExpr(..), AGenKind(..), ADef(..))
import ASyntaxUtil(findAExprs, findATypes, genKindExprs, aType, aTypeSizes)
import IntLit(IntLit(..))
import ErrorUtil(internalError)
import Flags(Flags, SATFlag(..), satBackend)
import Id(Id, getIdBaseString)
import ISyntaxUtil(iTAdd, iTMul, iTDiv, iTLog, iTMax, iTMin)
import ISyntax(fTVars)
import IType(IType(..))
import PPrint(ppReadable)
import PreIds(idAdd, idMul, idDiv, idLog, idMax, idMin, idNumEq,
              idTAdd, idTSub, idTMul, idTDiv, idTLog, idTExp, idTMax, idTMin)
import Prim(PrimOp(..))
import qualified STP as S
import Util(stableOrdNub)
import qualified Yices as Y

-- SCUnsat: no values of the variables satisfy the constraints.
-- SCSat: the constraints were not shown to be unsatisfiable.  (The query is
-- a relaxation, see below, so this is not a claim that a solution exists.)
data SizeCheckResult
    = SCSat
    | SCUnsat
    | SCUnknown
    deriving (Eq, Show)

-- -------------------------
-- The model
--
-- A size parameter is declared as "parameter [63 : 0]" in the generated
-- Verilog, so a variable is below 2^paramWidth.  That is the only assumption
-- about a variable.
--
-- An answer of the solver is used only when it holds for all values of the
-- variables, not just for those that bit vectors can represent.  A size is
-- encoded in valWidth bits as its value or, when the value does not fit, as
-- the largest bit vector ("top"): the encoding saturates.  Sums, products
-- with a constant, powers of two, maxima and minima are encoded this way
-- for all values.  The encoding of other sizes comes with exactness
-- conditions.  A proviso is asserted only under the exactness conditions of
-- its sizes, and a comparison is decided only when the exactness conditions
-- of its two sides follow from the provisos.

valWidth :: Integer
valWidth = 128

paramWidth :: Integer
paramWidth = 64

-- The saturation value: the encoding of every size that is at least this.
topVal :: Integer
topVal = 2 ^ valWidth - 1

-- A product of two sizes of which neither is a constant is computed only
-- when both are below 2^smallWidth.  This bounds the multiplier that the
-- solver has to reason about; a larger product is not decided.
smallWidth :: Integer
smallWidth = 32

-- The largest exponent whose power of two is below topVal.
maxExp :: Integer
maxExp = valWidth - 1

-- The numeric classes are limited by the callers; anything else here is a
-- compiler defect, not a constraint that may be dropped.
badProviso :: String -> Id -> [IType] -> a
badProviso fn cid args =
    internalError ("SizeSolver." ++ fn ++ ": unexpected proviso " ++
                   ppReadable cid ++ " with " ++ show (length args) ++ " arguments")

-- -------------------------
-- Yices / STP bit-vector operations

data SolverOps e = SolverOps
    { sMkConst  :: Integer -> Integer -> IO e      -- width, value
    , sMkVar    :: String -> Integer -> IO e       -- name, width
    , sTrue     :: e
    , sFalse    :: e
    , sAssert   :: e -> IO ()
    , sPush     :: IO ()
    , sPop      :: IO ()
    , sCheckSat :: IO (Maybe Bool)
    , sAnd      :: e -> e -> IO e
    , sOr       :: e -> e -> IO e
    , sNot      :: e -> IO e
    , sIteBV    :: e -> e -> e -> IO e
    , sEq       :: e -> e -> IO e
    , sAdd      :: Integer -> e -> e -> IO e       -- width
    , sSub      :: Integer -> e -> e -> IO e
    , sMul      :: Integer -> e -> e -> IO e
    , sShl      :: Integer -> e -> e -> IO e
    , sGe       :: e -> e -> IO e
    , sGt       :: e -> e -> IO e
    , sLe       :: e -> e -> IO e
    , sLt       :: e -> e -> IO e
    , sZExt     :: Integer -> Integer -> e -> IO e -- from width, to width
    , sLow      :: Integer -> e -> IO e            -- the low bits, of the given width
    }

mkYicesOps :: IO (SolverOps Y.Expr)
mkYicesOps = do
    ctx <- Y.mkContext
    t <- Y.mkTrue
    f <- Y.mkFalse
    return SolverOps
        { sMkConst  = Y.mkBVConstantFromInteger
        , sMkVar    = \_ w -> Y.mkUninterpretedTerm =<< Y.mkBitVectorType (fromInteger w)
        , sTrue     = t
        , sFalse    = f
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
        , sIteBV    = Y.mkIte
        , sEq       = Y.mkBVEq
        , sAdd      = \_ -> Y.mkBVAdd
        , sSub      = \_ -> Y.mkBVSub
        , sMul      = \_ -> Y.mkBVMul
        , sShl      = \_ -> Y.mkBVShiftLeft
        , sGe       = Y.mkBVGe
        , sGt       = Y.mkBVGt
        , sLe       = Y.mkBVLe
        , sLt       = Y.mkBVLt
        , sZExt     = \from to e -> Y.mkBVZeroExtend e (fromInteger (to - from))
        , sLow      = \w e -> Y.mkBVExtract e 0 (fromInteger (w - 1))
        }

mkSTPOps :: IO (SolverOps S.Expr)
mkSTPOps = do
    ctx <- S.mkContext
    t <- S.mkTrue ctx
    f <- S.mkFalse ctx
    return SolverOps
        { sMkConst  = S.mkBVConstantFromInteger ctx
        , sMkVar    = \nm w -> S.mkVar ctx nm =<< S.mkBitVectorType ctx (fromInteger w)
        , sTrue     = t
        , sFalse    = f
        , sAssert   = S.assert ctx
        , sPush     = S.ctxPush ctx
        , sPop      = S.ctxPop ctx
        , sCheckSat = do
            res <- S.query ctx f
            return $ case res of
                       S.Invalid -> Just True
                       S.Valid   -> Just False
                       _         -> Nothing
        , sAnd      = S.mkAnd ctx
        , sOr       = S.mkOr ctx
        , sNot      = S.mkNot ctx
        , sIteBV    = S.mkIte ctx
        , sEq       = S.mkEq ctx
        , sAdd      = \w -> S.mkBVAdd ctx (fromInteger w)
        , sSub      = \w -> S.mkBVSub ctx (fromInteger w)
        , sMul      = \w -> S.mkBVMul ctx (fromInteger w)
        , sShl      = \w -> S.mkBVShiftLeftExpr ctx (fromInteger w)
        , sGe       = S.mkBVGe ctx
        , sGt       = S.mkBVGt ctx
        , sLe       = S.mkBVLe ctx
        , sLt       = S.mkBVLt ctx
        , sZExt     = \from to e -> do
            z <- S.mkBVConstantFromInteger ctx (to - from) 0
            S.mkBVConcat ctx z e
        , sLow      = \w e -> S.mkBVExtract ctx 0 (fromInteger (w - 1)) e
        }

withSolver :: Flags -> (forall e. SolverOps e -> IO a) -> IO a
withSolver flags k =
    case satBackend flags of
      SAT_STP   -> mkSTPOps >>= k
      SAT_Yices -> mkYicesOps >>= k

sAndAll :: SolverOps e -> [e] -> IO e
sAndAll ops = foldM (sAnd ops) (sTrue ops)

sImplies :: SolverOps e -> e -> e -> IO e
sImplies ops a b = do
    na <- sNot ops a
    sOr ops na b

-- if c then t else e, on Booleans
sIteBool :: SolverOps e -> e -> e -> e -> IO e
sIteBool ops c t e = do
    ct <- sAnd ops c t
    nc <- sNot ops c
    ne <- sAnd ops nc e
    sOr ops ct ne

sValConst :: SolverOps e -> Integer -> IO e
sValConst ops = sMkConst ops valWidth

-- -------------------------
-- Encoding of sizes

data EncState e = EncState
    { esVars :: M.Map IType e
    , esNext :: Int
      -- The width of a variable: paramWidth for size parameters, and
      -- valWidth (a saturated value, so no assumption) for other variables.
    , esVarWidth :: Integer
    }

newEncState :: Integer -> EncState e
newEncState w = EncState M.empty 0 w

-- The encoding of a size: Enc value exact facts.
--  * value: valWidth bits.
--  * exact: when all of these hold, the size has a value and "value" is
--    the smaller of that value and topVal.
--  * facts: these hold for all values of the variables for which the size
--    has a value.  They are asserted for the sizes of a proviso, which have
--    a value whenever the proviso holds, and not for the sizes of a
--    comparison.
data Enc e = Enc e [e] [e]

freshVar :: SolverOps e -> EncState e -> String -> Integer -> IO (e, EncState e)
freshVar ops st pfx w = do
    let n = esNext st
    v <- sMkVar ops (pfx ++ "_" ++ show n) w
    return (v, st { esNext = n + 1 })

-- A fresh variable of the given width, as a value.
freshVal :: SolverOps e -> EncState e -> String -> Integer -> IO (e, EncState e)
freshVal ops st pfx w = do
    (v, st') <- freshVar ops st pfx w
    e <- if w == valWidth then return v else sZExt ops w valWidth v
    return (e, st')

-- The value of a type variable.
getParamVal :: SolverOps e -> EncState e -> IType -> IO (e, EncState e)
getParamVal ops st t =
    case M.lookup t (esVars st) of
      Just e  -> return (e, st)
      Nothing -> do
          let pfx = case t of
                      ITVar i -> "sz_" ++ getIdBaseString i
                      _       -> "sz_u"
          (e, st') <- freshVal ops st pfx (esVarWidth st)
          return (e, st' { esVars = M.insert t e (esVars st') })

-- e < 2^w
sFits :: SolverOps e -> Integer -> e -> IO e
sFits ops w e = do
    lim <- sValConst ops (2 ^ w)
    sLt ops e lim

-- The product of two values that are below 2^smallWidth.
sSmallMul :: SolverOps e -> e -> e -> IO e
sSmallMul ops a b = do
    let w2 = 2 * smallWidth
    a' <- sZExt ops smallWidth w2 =<< sLow ops smallWidth a
    b' <- sZExt ops smallWidth w2 =<< sLow ops smallWidth b
    p <- sMul ops w2 a' b'
    sZExt ops w2 valWidth p

-- The relation that defines q as the quotient of a by b, rounded up, for
-- b >= 1: q = 0 when a = 0, and otherwise b*q - b < a <= b*q.  "mul" has to
-- be exact for b with q.  Both bounds use the one product b*q: with a
-- second product for b*(q-1) the solver does not see that the two differ
-- by b, and a query can take minutes.
sCeilDivDef :: SolverOps e -> (e -> e -> IO e) -> e -> e -> e -> IO e
sCeilDivDef ops mul a b q = do
    zero <- sValConst ops 0
    one <- sValConst ops 1
    aZero <- sEq ops a zero
    qZero <- sEq ops q zero
    qPos <- sGe ops q one
    hi <- mul b q
    lo <- sSub ops valWidth hi b
    cLo <- sLt ops lo a
    cHi <- sLe ops a hi
    nz <- sAnd ops qPos =<< sAnd ops cLo cHi
    sIteBool ops aZero qZero nz

encodeIType :: SolverOps e -> EncState e -> IType -> IO (Enc e, EncState e)
encodeIType ops = go
  where
    inexact st = do
        -- a value that nothing is known about
        (v, st') <- freshVal ops st "sz_x" valWidth
        return (Enc v [sFalse ops] [], st')

    go st (ITNum n)
        | n >= 0 = do
            c <- sValConst ops (min n topVal)
            return (Enc c [] [], st)
        | otherwise = inexact st
    go st t@(ITVar _) = do
        (v, st') <- getParamVal ops st t
        return (Enc v [] [], st')
    go st (ITAp (ITAp (ITCon op _ _) a) b)
        | op == idTAdd = do
            (Enc ea xa fa, st1) <- go st a
            (Enc eb xb fb, st2) <- go st1 b
            top <- sValConst ops topVal
            s <- sAdd ops valWidth ea eb
            wrap <- sLt ops s ea
            res <- sIteBV ops wrap top s
            return (Enc res (xa ++ xb) (fa ++ fb), st2)
        | op == idTSub = do
            -- a difference has a value when it is not below zero; it is
            -- computed when the first operand is not saturated
            (Enc ea xa fa, st1) <- go st a
            (Enc eb xb fb, st2) <- go st1 b
            res <- sSub ops valWidth ea eb
            defined <- sGe ops ea eb
            known <- notTop ea
            fact <- underExact (xa ++ xb) defined
            return (Enc res (defined : known : xa ++ xb) (fact : fa ++ fb), st2)
        | op == idTMul, ITNum c <- a, isValConst c = mulConst st c b
        | op == idTMul, ITNum c <- b, isValConst c = mulConst st c a
        | op == idTMul = do
            (Enc ea xa fa, st1) <- go st a
            (Enc eb xb fb, st2) <- go st1 b
            top <- sValConst ops topVal
            zero <- sValConst ops 0
            one <- sValConst ops 1
            prod <- sSmallMul ops ea eb
            smallA <- sFits ops smallWidth ea
            smallB <- sFits ops smallWidth eb
            small <- sAnd ops smallA smallB
            zeroA <- sEq ops ea zero
            zeroB <- sEq ops eb zero
            isZero <- sOr ops zeroA zeroB
            -- a saturated factor times a factor of at least 1
            topA <- sEq ops ea top
            topB <- sEq ops eb top
            posA <- sGe ops ea one
            posB <- sGe ops eb one
            bigA <- sAnd ops topA posB
            bigB <- sAnd ops topB posA
            big <- sOr ops bigA bigB
            res <- sIteBV ops isZero zero =<< sIteBV ops small prod top
            known <- sOr ops isZero =<< sOr ops small big
            return (Enc res (known : xa ++ xb) (fa ++ fb), st2)
        | op == idTDiv, ITNum c <- b, isValConst c = do
            (Enc ea xa fa, st1) <- go st a
            (q, st2) <- freshVal ops st1 "div_q" paramWidth
            ec <- sValConst ops c
            guard <- sFits ops paramWidth ea
            if c == 0
              then return (Enc q [sFalse ops] (sFalse ops : fa), st2)
              else if c > 2 ^ paramWidth
              then do
                -- the quotient of a value below 2^paramWidth is 0 or 1
                zero <- sValConst ops 0
                one <- sValConst ops 1
                aZero <- sEq ops ea zero
                res <- sIteBV ops aZero zero one
                return (Enc res (guard : xa) fa, st2)
              else do
                def <- sCeilDivDef ops (sMul ops valWidth) ea ec q
                sAssert ops =<< sImplies ops guard def
                return (Enc q (guard : xa) fa, st2)
        | op == idTDiv = do
            (Enc ea xa fa, st1) <- go st a
            (Enc eb xb fb, st2) <- go st1 b
            (q, st3) <- freshVal ops st2 "div_q" smallWidth
            one <- sValConst ops 1
            defined <- sGe ops eb one
            smallA <- sFits ops smallWidth ea
            smallB <- sFits ops smallWidth eb
            guard <- sAnd ops defined =<< sAnd ops smallA smallB
            def <- sCeilDivDef ops (sSmallMul ops) ea eb q
            sAssert ops =<< sImplies ops guard def
            fact <- underExact (xa ++ xb) defined
            return (Enc q (guard : xa ++ xb) (fact : fa ++ fb), st3)
        | op == idTMax = do
            (Enc ea xa fa, st1) <- go st a
            (Enc eb xb fb, st2) <- go st1 b
            ge <- sGe ops ea eb
            res <- sIteBV ops ge ea eb
            return (Enc res (xa ++ xb) (fa ++ fb), st2)
        | op == idTMin = do
            (Enc ea xa fa, st1) <- go st a
            (Enc eb xb fb, st2) <- go st1 b
            le <- sLe ops ea eb
            res <- sIteBV ops le ea eb
            return (Enc res (xa ++ xb) (fa ++ fb), st2)
    go st (ITAp (ITCon op _ _) a)
        | op == idTLog = do
            -- v is the logarithm of a, rounded up, for 1 <= a <= 2^maxExp:
            -- v = 0 when a = 1, and otherwise 2^(v-1) < a <= 2^v.
            (Enc ea xa fa, st1) <- go st a
            (v, st2) <- freshVal ops st1 "log_v" (ceilLog2 valWidth)
            one <- sValConst ops 1
            zero <- sValConst ops 0
            lim <- sValConst ops (2 ^ maxExp)
            defined <- sGe ops ea one
            inRange <- sLe ops ea lim
            guard <- sAnd ops defined inRange
            aIsOne <- sEq ops ea one
            vIsZero <- sEq ops v zero
            vPos <- sGe ops v one
            vm1 <- sSub ops valWidth v one
            shLo <- sShl ops valWidth one vm1
            shHi <- sShl ops valWidth one v
            cLo <- sLt ops shLo ea
            cHi <- sLe ops ea shHi
            nz <- sAnd ops vPos =<< sAnd ops cLo cHi
            def <- sIteBool ops aIsOne vIsZero nz
            sAssert ops =<< sImplies ops guard def
            fact <- underExact xa defined
            return (Enc v (guard : xa) (fact : fa), st2)
        | op == idTExp = do
            (Enc ea xa fa, st1) <- go st a
            top <- sValConst ops topVal
            one <- sValConst ops 1
            lim <- sValConst ops maxExp
            inRange <- sLe ops ea lim
            pow <- sShl ops valWidth one ea
            res <- sIteBV ops inRange pow top
            return (Enc res xa fa, st1)
    go st _ = inexact st

    isValConst c = c >= 0 && c <= topVal

    notTop e = do
        top <- sValConst ops topVal
        sNot ops =<< sEq ops e top

    -- c * b
    mulConst st c b = do
        (Enc eb xb fb, st1) <- go st b
        if c == 0
          then do
            zero <- sValConst ops 0
            return (Enc zero xb fb, st1)
          else do
            top <- sValConst ops topVal
            ec <- sValConst ops c
            lim <- sValConst ops (topVal `div` c)
            fits <- sLe ops eb lim
            prod <- sMul ops valWidth ec eb
            res <- sIteBV ops fits prod top
            return (Enc res xb fb, st1)

    -- a condition on operands is meaningful when their encodings are exact
    underExact xs cond = do
        exact <- sAndAll ops xs
        sImplies ops exact cond

-- Whether two encoded values can be compared: not when both are saturated.
-- For values that can be compared, a relation (=, /=, <, <=, >, >=) holds
-- between two sizes when it holds between their encodings.
sComparable :: SolverOps e -> e -> e -> IO e
sComparable ops e1 e2 = do
    top <- sValConst ops topVal
    t1 <- sEq ops e1 top
    t2 <- sEq ops e2 top
    sNot ops =<< sAnd ops t1 t2

-- The encoding of a constraint: CEnc relation exact facts.  The relation is
-- between the encoded sizes; "exact" are the conditions under which it is
-- the relation between the sizes; "facts" hold whenever the constraint holds.
data CEnc e = CEnc e [e] [e]

encodeConstraint :: SolverOps e -> EncState e -> SizeConstraint -> IO (CEnc e, EncState e)
encodeConstraint ops st c =
    case c of
      SCProviso cid [a, b, r]
          | cid == idAdd -> rel (sEq ops) (ITAp (ITAp iTAdd a) b) r
          | cid == idMul -> rel (sEq ops) (ITAp (ITAp iTMul a) b) r
          | cid == idDiv -> rel (sEq ops) (ITAp (ITAp iTDiv a) b) r
          | cid == idMax -> rel (sEq ops) (ITAp (ITAp iTMax a) b) r
          | cid == idMin -> rel (sEq ops) (ITAp (ITAp iTMin a) b) r
      SCProviso cid [a, r]
          | cid == idLog   -> rel (sEq ops) (ITAp iTLog a) r
          | cid == idNumEq -> rel (sEq ops) a r
      SCProviso cid args -> badProviso "encodeConstraint" cid args
      SCGe a b  -> rel (sGe ops) a b
      SCGt a b  -> rel (sGt ops) a b
      SCEq a b  -> rel (sEq ops) a b
      SCNeq a b -> rel (\x y -> sNot ops =<< sEq ops x y) a b
  where
    rel op a b = do
        (Enc ea xa fa, st1) <- encodeIType ops st a
        (Enc eb xb fb, st2) <- encodeIType ops st1 b
        r <- op ea eb
        cmpOK <- sComparable ops ea eb
        return (CEnc r (cmpOK : xa ++ xb) (fa ++ fb), st2)

-- Assert constraints as far as they are known to hold for all values of the
-- variables that satisfy them: each relation under its exactness conditions.
-- Every assignment of naturals that satisfies the constraints satisfies
-- these assertions, so "unsatisfiable" carries over to the constraints.
assertRelaxed :: SolverOps e -> EncState e -> [SizeConstraint] -> IO (EncState e)
assertRelaxed ops = foldM step
  where
    step st c = do
        (CEnc r xs fs, st') <- encodeConstraint ops st c
        mapM_ (sAssert ops) fs
        exact <- sAndAll ops xs
        sAssert ops =<< sImplies ops exact r
        return st'

-- Assert constraints together with the exactness of their encodings.  An
-- assignment that satisfies these assertions satisfies the constraints.
assertStrict :: SolverOps e -> EncState e -> [SizeConstraint] -> IO (EncState e)
assertStrict ops = foldM step
  where
    step st c = do
        (CEnc r xs _, st') <- encodeConstraint ops st c
        mapM_ (sAssert ops) xs
        sAssert ops r
        return st'

-- -------------------------
-- Queries

-- Whether a set of constraints is unsatisfiable.
checkSizeProvisos :: Flags -> [SizeConstraint] -> IO SizeCheckResult
checkSizeProvisos _ [] = return SCSat
checkSizeProvisos flags cs =
    withSolver flags $ \ops -> do
        _ <- assertRelaxed ops (newEncState paramWidth) cs
        res <- sCheckSat ops
        return $ case res of
                   Just True  -> SCSat
                   Just False -> SCUnsat
                   Nothing    -> SCUnknown

-- Whether "t1 op t2" has the same answer for all values of the variables
-- that satisfy the assumptions: Just the answer, or Nothing when it depends
-- on the values or could not be decided.  For the answer True the solver
-- has to refute "the sides are not exact, or the comparison is false", so
-- a side that can be without a value (a subtraction below zero) or that the
-- encoding does not compute leaves the comparison undecided.
checkSizeComparison :: Flags -> [SizeConstraint] -> PrimOp -> IType -> IType -> IO (Maybe Bool)
checkSizeComparison = sizeComparison paramWidth

-- The same for variables that are not all size parameters: nothing is
-- assumed about the value of a variable.
checkSizeComparisonAnyVars :: Flags -> [SizeConstraint] -> PrimOp -> IType -> IType -> IO (Maybe Bool)
checkSizeComparisonAnyVars = sizeComparison valWidth

sizeComparison :: Integer -> Flags -> [SizeConstraint] -> PrimOp -> IType -> IType -> IO (Maybe Bool)
sizeComparison varWidth flags assumps op t1 t2 =
    case op of
      PrimIntegerEQ -> run (\ops -> sEq ops)
      PrimIntegerLE -> run (\ops -> sLe ops)
      PrimIntegerLT -> run (\ops -> sLt ops)
      _             -> return Nothing
  where
    run :: (forall e. SolverOps e -> e -> e -> IO e) -> IO (Maybe Bool)
    run mkCmp =
        withSolver flags $ \ops -> do
            st1 <- assertRelaxed ops (newEncState varWidth) assumps
            (Enc e1 x1 _, st2) <- encodeIType ops st1 t1
            (Enc e2 x2 _, _)   <- encodeIType ops st2 t2
            cmpOK <- sComparable ops e1 e2
            exact <- sAndAll ops (cmpOK : x1 ++ x2)
            cmp <- mkCmp ops e1 e2
            ncmp <- sNot ops cmp
            let holdsAlways p = do
                    sPush ops
                    good <- sAnd ops exact p
                    sAssert ops =<< sNot ops good
                    res <- sCheckSat ops
                    sPop ops
                    return (res == Just False)
            isTrue <- holdsAlways cmp
            if isTrue
              then return (Just True)
              else do
                isFalse <- holdsAlways ncmp
                return (if isFalse then Just False else Nothing)

-- The symbolic widths of the ports, signals and expressions of a module.
-- The generated Verilog declares a signal as [width - 1 : 0], and a Bluesim
-- specialization with a zero-width port is rejected at link time, so each
-- width has to be at least 1.  (A module argument that is a parameter is an
-- input here.)
collectPosHardwareWidths :: APackage -> [ASize]
collectPosHardwareWidths apkg =
    stableOrdNub [ sz | sz <- widths, not (isConcreteSize sz), all (`elem` paramSet) (fTVars (aSizeToIType sz)) ]
  where
    paramSet = apkg_size_params apkg
    isConcatZeroPad (ASInt _ _ (IntLit { ilValue = 0 })) = True
    isConcatZeroPad _ = False
    exprSizes e@(APrim _ _ PrimConcat args) =
        aTypeSizes (aType e) ++ concatMap exprSizes (filter (not . isConcatZeroPad) args)
    exprSizes e@(APrim _ _ _ args) =
        aTypeSizes (aType e) ++ concatMap exprSizes args
    exprSizes e@(AMethCall _ _ _ args) =
        aTypeSizes (aType e) ++ concatMap exprSizes args
    exprSizes e@(ATuple _ elems) =
        aTypeSizes (aType e) ++ concatMap exprSizes elems
    exprSizes e@(ATupleSel _ inner _) =
        aTypeSizes (aType e) ++ exprSizes inner
    exprSizes e@(ANoInlineFunCall _ _ _ args) =
        aTypeSizes (aType e) ++ concatMap exprSizes args
    exprSizes e@(AFunCall _ _ _ _ args) =
        aTypeSizes (aType e) ++ concatMap exprSizes args
    exprSizes e@(AGenFor _ _ _ kind body lds) =
        aTypeSizes (aType e) ++
        (case kind of
           AGKPack ew -> [ew]
           AGKFold { agk_acc_w = aw } -> [aw]) ++
        [ sz | ADef _ dt _ _ <- lds, sz <- aTypeSizes dt ] ++
        concatMap exprSizes (genKindExprs kind ++ [body] ++ map adef_expr lds)
    exprSizes e = aTypeSizes (aType e)
    widths = concatMap aTypeSizes (findATypes (:[]) apkg) ++
             [ sz | AAI_Inout _ sz <- apkg_inputs apkg ] ++
             concatMap exprSizes (findAExprs (:[]) apkg)

-- Find default values for the size parameters of the generated Verilog
-- module: values that satisfy the constraints.  Values of at least 1 are
-- preferred to 0 and small values to large ones, but the result is not
-- claimed to be the least solution.  Nothing: no values were found, which
-- does not mean that there are none.
findDefaultSizeParams :: Flags -> [Id] -> [SizeConstraint] -> IO (Maybe (M.Map Id Integer))
findDefaultSizeParams _ [] _ = return (Just M.empty)
findDefaultSizeParams flags sizeParams cs = do
    let posCs = cs ++ [ SCGe (ITVar p) (ITNum 1) | p <- sizeParams ]
    firstJustM [ return (fastWitnessSearch 1 sizeParams posCs)
               , smtWitnessSearch flags 1 sizeParams posCs
               , return (fastWitnessSearch 0 sizeParams cs)
               , smtWitnessSearch flags 0 sizeParams cs ]
  where
    firstJustM [] = return Nothing
    firstJustM (m : ms) = do
        r <- m
        case r of
          Just _  -> return r
          Nothing -> firstJustM ms

-- Constants of the constraints, as hints for the values to try.
collectConsts :: [SizeConstraint] -> [Integer]
collectConsts = concatMap goC
  where
    goC (SCProviso _ ts) = concatMap goT ts
    goC (SCGe a b)       = goT a ++ goT b
    goC (SCGt a b)       = goT a ++ goT b
    goC (SCEq a b)       = goT a ++ goT b
    goC (SCNeq a b)      = goT a ++ goT b
    goT (ITNum n) | n >= 0 && n <= 4096 = [n]
    goT (ITAp f a) = goT f ++ goT a
    goT _ = []

-- Try small values, in increasing order, with exact evaluation.
fastWitnessSearch :: Integer -> [Id] -> [SizeConstraint] -> Maybe (M.Map Id Integer)
fastWitnessSearch lo sizeParams cs
    | length sizeParams > 3 = Nothing
    | otherwise = case filter (`checkAllExact` cs) envs of
                    (m : _) -> Just m
                    []      -> Nothing
  where
    hints = concatMap (\c -> [c, c + 1, 2 * c]) (collectConsts cs)
    cands = take 24 $ stableOrdNub $ sort $ filter (>= lo) ([0 .. 16] ++ [32] ++ hints)
    envs = [ M.fromList (zip sizeParams tuple) | tuple <- tuples (length sizeParams) ]
    tuples :: Int -> [[Integer]]
    tuples 0 = [[]]
    tuples k = [ x : rest | x <- cands, rest <- tuples (k - 1) ]

-- Ask the solver, for assignments in which all sizes are exact: the least
-- value of the first parameter, then of the second with the first fixed,
-- and so on.  The result is checked by exact evaluation.
smtWitnessSearch :: Flags -> Integer -> [Id] -> [SizeConstraint] -> IO (Maybe (M.Map Id Integer))
smtWitnessSearch flags lo sizeParams cs =
    withSolver flags $ \ops -> do
        (vars, st0) <- foldM (\(vs, st) p -> do
                                 (v, st') <- getParamVal ops st (ITVar p)
                                 return ((p, v) : vs, st'))
                             ([], newEncState paramWidth) sizeParams
        _ <- assertStrict ops st0 cs
        sat0 <- sCheckSat ops
        case sat0 of
          Just True -> do
              let solveOne (Just acc) (p, v) = do
                      mval <- binSearch ops v lo (2 ^ paramWidth - 1)
                      case mval of
                        Nothing -> return Nothing
                        Just val -> do
                            vc <- sValConst ops val
                            sAssert ops =<< sEq ops v vc
                            return (Just (M.insert p val acc))
                  solveOne Nothing _ = return Nothing
              menv <- foldM solveOne (Just M.empty) (reverse vars)
              return $ case menv of
                         Just env | checkAllExact env cs -> Just env
                         _ -> Nothing
          _ -> return Nothing
  where
    -- The least value of v in [l, h], given that one exists.  Nothing when
    -- the solver gives no answer.
    binSearch ops v l h
        | l >= h    = return (Just l)
        | otherwise = do
            let mid = l + (h - l) `div` 2
            sPush ops
            mc <- sValConst ops mid
            sAssert ops =<< sLe ops v mc
            sat <- sCheckSat ops
            sPop ops
            case sat of
              Just True  -> binSearch ops v l mid
              Just False -> binSearch ops v (mid + 1) h
              Nothing    -> return Nothing
