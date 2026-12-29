{-# LANGUAGE PatternSynonyms #-}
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
    substITypeSizes,
    substASizeByName
) where

import qualified Data.List as L
import qualified Data.Map.Strict as M

import ErrorUtil(internalError)
import Eval(NFData(..))
import Id(Id, getIdBaseString)
import ISyntax(normITAp)
import ISyntaxUtil(iTAdd, iTSub, iTMul, iTDiv, iTLog, iTExp, iTMax, iTMin)
import IType(IType(..))
import PreIds(idTAdd, idTSub, idTMul, idTDiv, idTLog, idTExp)
import PPrint
import Util(itos)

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
eqASize (ASize a) (ASize b) = a == b || toLin a == toLin b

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
