{-# LANGUAGE CPP, DeriveDataTypeable, PatternSynonyms #-}
module ASize (
    ASize(..),
    pattern SizeConst,
    pattern SizeVar,
    isConcreteSize,
    concreteSize,
    aSizeConcrete,
    aSizeAdd,
    aSizeSub,
    aSizeMul,
    aSizeDiv,
    aSizeLog2,
    aSizeExp2,
    aSizeMax,
    aSizeMin,
    eqASize,
    normNumIType,
    solveLinearVar,
    substITypeSizes,
    substASizeByName
) where

#if defined(__GLASGOW_HASKELL__) && (__GLASGOW_HASKELL__ >= 804)
import Prelude hiding ((<>))
#endif

import qualified Data.Generics as Generic
import qualified Data.Map.Strict as M
import qualified Data.Set as S

import ErrorUtil(internalError)
import Eval(NFData(..))
import Id(Id, getIdBaseString)
import ISyntax(normITAp, fTVars)
import ISyntaxUtil(iTAdd, iTSub, iTMul, iTDiv, iTLog, iTExp, iTMax, iTMin)
import IType(IType(..))
import PreIds(idTAdd, idTSub, idTMul, idTExp)
import PPrint
import Util(itos)

-- Bit-width and array-length representation in ASyntax, backed directly by
-- numeric (IKNum) ITypes so ISyntax and ASyntax share one size representation.
newtype ASize = ASize { aSizeToIType :: IType }
    deriving (Eq, Ord, Generic.Data)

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
    | otherwise = ASize raw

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
solveLinearVar v lhs rhs =
    let (m, c) = subLin (toLin lhs) (toLin rhs)
    in  case M.lookup (ITVar v) m of
          Just k | k /= 0 ->
              let restM = M.delete (ITVar v) m
              in  if any (S.member v . fTVars) (M.keys restM)
                  then Nothing
                  else
                    let sgn = if k > 0 then -1 else 1
                        d   = abs k
                        c'  = sgn * c
                        terms = [ (atom, sgn * coeff) | (atom, coeff) <- M.toList restM ]
                        posTs = [ mkTerm atom coeff | (atom, coeff) <- terms, coeff > 0 ]
                                ++ [ ITNum c' | c' > 0 ]
                        negTs = [ mkTerm atom (-coeff) | (atom, coeff) <- terms, coeff < 0 ]
                                ++ [ ITNum (-c') | c' < 0 ]
                        mkTerm atom 1 = atom
                        mkTerm atom n = normITAp (ITAp iTMul (ITNum n)) atom
                        sumTs []     = ITNum 0
                        sumTs (x:xs) = foldl (\acc t -> normITAp (ITAp iTAdd acc) t) x xs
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
              (ITCon op _ _, ITNum x) | op == idTExp && (x < 0 || x >= 63) -> ITAp f' a'
              _ -> normITAp f' a'
    go (ITForAll i k b) = ITForAll i k (substITypeSizes (M.delete (getIdBaseString i) env) b)
    go t = t

substASizeByName :: M.Map String Integer -> ASize -> ASize
substASizeByName env (ASize t) = ASize (substITypeSizes env t)
