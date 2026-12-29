{-# LANGUAGE CPP, PatternSynonyms #-}
module ASize (
    ASize(..),
    pattern SizeConst,
    pattern SizeVar,
    isConcreteSize,
    concreteSize,
    aSizeConcrete,
    aSizeAdd,
    aSizeSum,
    aSizeSub,
    aSizeMul,
    aSizeDiv,
    aSizeLog2,
    aSizeExp2,
    aSizeMax,
    aSizeMin,
    eqASize,
    aSizeGeKnown,
    aSizeGeSides,
    aSizeDefinedReqs,
    normNumIType,
    solveLinearVar, solveLinearVarNoDiv,
    substITypeSizes,
    substASizeByName,
    SizeConstraint(..),
    ceilLog2,
    evalITypeExact,
    checkAllExact,
    violatedConstraints
) where

#if defined(__GLASGOW_HASKELL__) && (__GLASGOW_HASKELL__ >= 804)
import Prelude hiding ((<>))
#endif

import Data.List(foldl')
import qualified Data.List as L
import qualified Data.Generics as Generic
import qualified Data.Map.Strict as M
import qualified Data.Set as S

import ErrorUtil(internalError)
import Eval(NFData(..))
import Id(Id, getIdBaseString)
import ISyntax(normITAp, fTVars)
import ISyntaxUtil(iTAdd, iTSub, iTMul, iTDiv, iTLog, iTExp, iTMax, iTMin)
import IType(IType(..))
import PreIds(idAdd, idMul, idDiv, idLog, idMax, idMin, idNumEq,
              idTAdd, idTSub, idTMul, idTDiv, idTLog, idTExp, idTMax, idTMin)
import PPrint
import Util(itos, stableOrdNub)

-- Bit-width and array-length representation in ASyntax, backed directly by
-- numeric (IKNum) ITypes so ISyntax and ASyntax share one size representation.
newtype ASize = ASize { aSizeToIType :: IType }
    deriving (Eq, Ord)

pattern SizeConst :: Integer -> ASize
pattern SizeConst n = ASize (ITNum n)

pattern SizeVar :: Id -> ASize
pattern SizeVar i = ASize (ITVar i)

instance NFData ASize where
    rnf (ASize t) = rnf t

instance Show ASize where
    showsPrec p (SizeConst n) = showsPrec p n
    showsPrec p (ASize t)     = showParen (p > 10) (showString "ASize " . showsPrec 11 t)

instance PPrint ASize where
    pPrint _ _ (SizeConst n) = text (itos n)
    pPrint d p (ASize t)     = pPrint d p t

isConcreteSize :: ASize -> Bool
isConcreteSize (SizeConst _) = True
isConcreteSize _             = False

concreteSize :: ASize -> Maybe Integer
concreteSize (SizeConst n) = Just n
concreteSize _             = Nothing

aSizeConcrete :: String -> ASize -> Integer
aSizeConcrete _ (SizeConst n) = n
aSizeConcrete caller sz =
    internalError (caller ++ ": unexpected symbolic ASize: " ++ ppReadable sz)

aSizeAdd :: ASize -> ASize -> ASize
aSizeAdd (SizeConst 0) b         = b
aSizeAdd a         (SizeConst 0) = a
aSizeAdd (ASize a) (ASize b)     =
    case normITAp (ITAp iTAdd a) b of
      ITNum n -> SizeConst n
      raw     -> linToASize (addLin (toLin a) (toLin b)) raw

aSizeSub :: ASize -> ASize -> ASize
aSizeSub a         (SizeConst 0) = a
aSizeSub (ASize a) (ASize b)     =
    case normITAp (ITAp iTSub a) b of
      ITNum n -> SizeConst n
      raw     -> linToASize (subLin (toLin a) (toLin b)) raw

linToASize :: Lin -> IType -> ASize
linToASize (m, c) raw
    | M.null m && c >= 0 = SizeConst c
    | [(atom, 1)] <- M.toList m =
        if c == 0 then ASize atom
        else if c > 0 then ASize (normITAp (ITAp iTAdd atom) (ITNum c))
        else ASize (ITAp (ITAp iTSub atom) (ITNum (-c)))
    -- An atom that occurs more than once is collected into one term, so
    -- that adding a size to itself repeatedly does not grow the expression.
    | length occurrences > length atoms, c >= 0, all ((> 0) . snd) terms,
      (t : ts) <- map term terms ++ [ ITNum c | c > 0 ] =
        ASize (L.foldl' (\x y -> ITAp (ITAp iTAdd x) y) t ts)
    | otherwise = ASize raw
  where
    occurrences = linAtoms raw
    atoms = firstSeenAtoms occurrences
    terms = [ (t, k) | t <- atoms, Just k <- [M.lookup t m] ]
    term (t, 1) = t
    term (t, k) = ITAp (ITAp iTMul (ITNum k)) t

-- The sum of a list of sizes.  The fold is strict and from the left, so the
-- stack does not grow with the list, and every caller that sums the same
-- sizes builds the same expression.
aSizeSum :: [ASize] -> ASize
aSizeSum = L.foldl' aSizeAdd (SizeConst 0)

aSizeMul :: ASize -> ASize -> ASize
aSizeMul (SizeConst 0) _         = SizeConst 0
aSizeMul _         (SizeConst 0) = SizeConst 0
aSizeMul (SizeConst 1) b         = b
aSizeMul a         (SizeConst 1) = a
aSizeMul (ASize a) (ASize b)     = ASize (normITAp (ITAp iTMul a) b)

aSizeDiv :: ASize -> ASize -> ASize
aSizeDiv a         (SizeConst 1) = a
aSizeDiv (ASize a) (ASize b)     = ASize (normITAp (ITAp iTDiv a) b)

aSizeLog2 :: ASize -> ASize
aSizeLog2 (ASize a) = ASize (normITAp iTLog a)

aSizeExp2 :: ASize -> ASize
aSizeExp2 (ASize a) = ASize (normITAp iTExp a)

aSizeMax :: ASize -> ASize -> ASize
aSizeMax (SizeConst 0) b         = b
aSizeMax a         (SizeConst 0) = a
aSizeMax (ASize a) (ASize b)     = ASize (normITAp (ITAp iTMax a) b)

aSizeMin :: ASize -> ASize -> ASize
aSizeMin (SizeConst 0) _         = SizeConst 0
aSizeMin _         (SizeConst 0) = SizeConst 0
aSizeMin (ASize a) (ASize b)     = ASize (normITAp (ITAp iTMin a) b)

-- Algebraic equality over linear combinations of numeric ITypes (using
-- existing Ord IType internally; returns only Bool so intern order cannot leak).
eqASize :: ASize -> ASize -> Bool
eqASize (ASize a) (ASize b) = a == b || toLin (normNumIType a) == toLin (normNumIType b)

-- Whether a >= b holds for all values of the atoms: the linear form of
-- a - b has no negative coefficient and no negative constant.  (An atom is a
-- size, so it is never negative.)
aSizeGeKnown :: ASize -> ASize -> Bool
aSizeGeKnown (ASize a) (ASize b) =
    let (m, c) = subLin (toLin a) (toLin b)
    in  c >= 0 && all (>= 0) (M.elems m)

-- The claim a >= b written without subtraction, as (l, r) with a - b = l - r:
-- l has the terms of a - b with a positive coefficient and r has the others.
-- The terms keep the order of their first occurrence in a and b, so that the
-- result does not depend on the order of IType.
aSizeGeSides :: ASize -> ASize -> (ASize, ASize)
aSizeGeSides (ASize a) (ASize b) =
    let (m, c) = subLin (toLin a) (toLin b)
        terms = [ (t, k) | t <- firstSeenAtoms (linAtoms a ++ linAtoms b),
                           Just k <- [M.lookup t m] ]
        term (t, k) = aSizeMul (SizeConst (abs k)) (ASize t)
        side ts k0 = L.foldl' aSizeAdd (SizeConst 0) (map term ts ++ [SizeConst k0])
    in  (side (filter ((> 0) . snd) terms) (max c 0),
         side (filter ((< 0) . snd) terms) (max (negate c) 0))

type Lin = (M.Map IType Integer, Integer)

addLin :: Lin -> Lin -> Lin
addLin (m1, c1) (m2, c2) =
    (M.filter (/= 0) (M.unionWith (+) m1 m2), c1 + c2)

subLin :: Lin -> Lin -> Lin
subLin l1 (m2, c2) = addLin l1 (M.map negate m2, negate c2)

scaleLin :: Integer -> Lin -> Lin
scaleLin 0 _      = (M.empty, 0)
scaleLin 1 l      = l
scaleLin k (m, c) = (M.map (* k) m, k * c)

toLin :: IType -> Lin
toLin (ITNum n) = (M.empty, n)
toLin (ITAp (ITAp (ITCon op _ _) a) b)
    | op == idTAdd = addLin (toLin a) (toLin b)
    | op == idTSub =
        case (a, b) of
          (ITNum x, ITNum y) | x < y -> (M.singleton (ITAp (ITAp iTSub a) b) 1, 0)
          _                          -> subLin (toLin a) (toLin b)
    | op == idTMul, ITNum k <- a, k /= 0 = scaleLin k (toLin b)
    | op == idTMul, ITNum k <- b, k /= 0 = scaleLin k (toLin a)
toLin t = (M.singleton t 1, 0)

-- The distinct members of a list of atoms, in the order of their first
-- occurrence.
firstSeenAtoms :: [IType] -> [IType]
firstSeenAtoms = reverse . fst . L.foldl' see ([], M.empty)
  where
    see (ts, seen) t = case M.lookup t seen of
                         Just () -> (ts, seen)
                         Nothing -> (t : ts, M.insert t () seen)

-- The atoms of toLin, in the order in which they occur in the type.
linAtoms :: IType -> [IType]
linAtoms (ITNum _) = []
linAtoms t@(ITAp (ITAp (ITCon op _ _) a) b)
    | op == idTAdd = linAtoms a ++ linAtoms b
    | op == idTSub =
        case (a, b) of
          (ITNum x, ITNum y) | x < y -> [t]
          _                          -> linAtoms a ++ linAtoms b
    | op == idTMul, ITNum k <- a, k /= 0 = linAtoms b
    | op == idTMul, ITNum k <- b, k /= 0 = linAtoms a
linAtoms t = [t]

-- The requirements (l >= r) under which every type function in a size has a
-- value that the generated Verilog computes: TSub#(a,b) needs a >= b,
-- TDiv#(a,b) needs b >= 1, TLog#(a) needs a >= 1, and TExp#(a) needs 63 >= a,
-- because the Verilog computes a size in 64 bits.  A requirement between two
-- numbers that holds is left out.
aSizeDefinedReqs :: ASize -> [(ASize, ASize)]
aSizeDefinedReqs (ASize t0) = filter (not . holds) (go t0)
  where
    go (ITAp (ITAp (ITCon op _ _) a) b)
        | op == idTSub = (ASize a, ASize b) : rest
        | op == idTDiv = (ASize b, SizeConst 1) : rest
        | otherwise    = rest
      where rest = go a ++ go b
    go (ITAp (ITCon op _ _) a)
        | op == idTLog = (ASize a, SizeConst 1) : go a
        | op == idTExp = (SizeConst 63, ASize a) : go a
    go (ITAp f a) = go f ++ go a
    go _ = []
    holds (SizeConst l, SizeConst r) = l >= r
    holds _ = False

-- Normalize a numeric IType recursively, folding concrete operators and
-- linear addition/subtraction identities (e.g. TSub (TAdd w 1) 1 -> w).
normNumIType :: IType -> IType
normNumIType (ITAp (ITAp (ITCon op _ _) a) b)
    | op == idTAdd = aSizeToIType (aSizeAdd (ASize (normNumIType a)) (ASize (normNumIType b)))
    | op == idTSub = aSizeToIType (aSizeSub (ASize (normNumIType a)) (ASize (normNumIType b)))
normNumIType (ITAp f a)       = normITAp (normNumIType f) (normNumIType a)
normNumIType (ITForAll i k b) = ITForAll i k (normNumIType b)
normNumIType t                = t

-- Solve linear equation `lhs == rhs` for KNum variable `v` when `v` occurs
-- linearly and does not appear inside any other remaining term.
solveLinearVar :: Id -> IType -> IType -> Maybe IType
solveLinearVar = solveLinearVarWith (const True)

-- The same, only when the coefficient of `v` is 1 or -1, so that the
-- solution has no division.
solveLinearVarNoDiv :: Id -> IType -> IType -> Maybe IType
solveLinearVarNoDiv = solveLinearVarWith (== 1)

solveLinearVarWith :: (Integer -> Bool) -> Id -> IType -> IType -> Maybe IType
solveLinearVarWith coeffOK v lhs rhs =
    let (m, c) = subLin (toLin lhs) (toLin rhs)
    in  case M.lookup (ITVar v) m of
          Just k | k /= 0, coeffOK (abs k) ->
              let restM = M.delete (ITVar v) m
              in  if any (S.member v . fTVars) (M.keys restM)
                  then Nothing
                  else
                    let sgn = if k > 0 then -1 else 1
                        d   = abs k
                        c'  = sgn * c
                        -- in the order of the source, not that of the map
                        -- (which follows the order in which names were made)
                        atoms = stableOrdNub (linAtoms lhs ++ linAtoms rhs)
                        terms = [ (atom, sgn * coeff)
                                | atom <- atoms, Just coeff <- [M.lookup atom restM] ]
                        posTs = [ mkTerm atom coeff | (atom, coeff) <- terms, coeff > 0 ]
                                ++ [ ITNum c' | c' > 0 ]
                        negTs = [ mkTerm atom (-coeff) | (atom, coeff) <- terms, coeff < 0 ]
                                ++ [ ITNum (-c') | c' < 0 ]
                        mkTerm atom 1 = atom
                        mkTerm atom n = normITAp (ITAp iTMul (ITNum n)) atom
                        sumTs []     = ITNum 0
                        sumTs (x:xs) = foldl' (\acc t -> normITAp (ITAp iTAdd acc) t) x xs
                    in  case (posTs, negTs) of
                          ([], _:_) -> Nothing
                          _ -> let posIT = sumTs posTs
                                   negIT = sumTs negTs
                                   numIT = if null negTs
                                           then posIT
                                           else normITAp (ITAp iTSub posIT) negIT
                                   resIT = if d == 1
                                           then numIT
                                           else normITAp (ITAp iTDiv numIT) (ITNum d)
                               in  Just (normNumIType resIT)
          _ -> Nothing

substITypeSizes :: M.Map String Integer -> IType -> IType
substITypeSizes env = go
  where
    go t@(ITVar i) = maybe t ITNum (M.lookup (getIdBaseString i) env)
    go (ITAp f a) =
        let f' = go f
            a' = go a
        in  case (f', a') of
              (ITCon op _ _, ITNum x) | op == idTExp && (x < 0 || x >= 64) -> ITAp f' a'
              _ -> normITAp f' a'
    go (ITForAll i k b) = ITForAll i k (substITypeSizes (M.delete (getIdBaseString i) env) b)
    go t = t

substASizeByName :: M.Map String Integer -> ASize -> ASize
substASizeByName env (ASize t) = ASize (substITypeSizes env t)

-- -------------------------
-- Constraints over the numeric (KNum) type variables of a synthesized module
-- with size parameters, and their exact evaluation for given values of the
-- variables.  The value of a variable is a natural number.
--
-- This is here, and not in SizeSolver, because the constraints are stored in
-- the .ba file and are evaluated when Bluesim specializes a module: the
-- programs that only read .ba files are linked without the solver libraries.

data SizeConstraint
    = SCProviso Id [IType]
    | SCGe IType IType
    | SCGt IType IType
    | SCEq IType IType
    | SCNeq IType IType
    deriving (Eq, Show)

-- The logarithm to base 2, rounded up; 0 for n <= 1.
ceilLog2 :: Integer -> Integer
ceilLog2 n
    | n <= 1    = 0
    | otherwise = bitLen (n - 1)
  where
    bitLen 0 = 0
    bitLen k = 1 + bitLen (k `div` 2)

-- The largest exponent that the exact evaluator computes.
maxExactExp :: Integer
maxExactExp = 65536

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
            if va <= maxExactExp then Just (2 ^ va) else Nothing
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
      -- The numeric classes are limited by the callers; anything else here
      -- is a compiler defect, not a constraint that may be dropped.
      SCProviso cid args ->
          internalError ("ASize.checkConstraintExact: unexpected proviso " ++
                         ppReadable cid ++ " with " ++
                         show (length args) ++ " arguments")
      SCGe a b  -> eq2 (>=) a b
      SCGt a b  -> eq2 (>)  a b
      SCEq a b  -> eq2 (==) a b
      SCNeq a b -> eq2 (/=) a b
  where
    fromJustBool = maybe False id
    eq2 op a b = fromJustBool $ op <$> evalITypeExact env a <*> evalITypeExact env b
    eq3 op a b r = fromJustBool $ do
        va <- evalITypeExact env a
        vb <- evalITypeExact env b
        vr <- evalITypeExact env r
        return (op va vb == vr)

-- Whether the constraints hold for the given values of the variables.
checkAllExact :: M.Map Id Integer -> [SizeConstraint] -> Bool
checkAllExact env = all (checkConstraintExact env)

-- The constraints that do not hold for the given values of the variables.
-- A constraint with an exponent above maxExactExp is not evaluated, so it
-- is not reported.
violatedConstraints :: M.Map Id Integer -> [SizeConstraint] -> [SizeConstraint]
violatedConstraints env cs =
    [ c | c <- cs
        , not (any beyondExact (constraintSizes c))
        , not (checkConstraintExact env c) ]
  where
    constraintSizes (SCProviso _ ts) = ts
    constraintSizes (SCGe a b)  = [a, b]
    constraintSizes (SCGt a b)  = [a, b]
    constraintSizes (SCEq a b)  = [a, b]
    constraintSizes (SCNeq a b) = [a, b]
    beyondExact (ITAp (ITCon op _ _) a)
        | op == idTExp =
            beyondExact a || maybe False (> maxExactExp) (evalITypeExact env a)
    beyondExact (ITAp f a) = beyondExact f || beyondExact a
    beyondExact _ = False
