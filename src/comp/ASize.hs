{-# LANGUAGE CPP, DeriveDataTypeable, PatternSynonyms #-}
module ASize (
    ASize(..),
    pattern SizeConst,
    pattern SizeVar,
    isConcreteSize,
    concreteSize,
    aSizeConcrete,
    aSizeAdd,
    aSizeMul
) where

#if defined(__GLASGOW_HASKELL__) && (__GLASGOW_HASKELL__ >= 804)
import Prelude hiding ((<>))
#endif

import qualified Data.Generics as Generic

import ErrorUtil(internalError)
import Eval(NFData(..))
import Id(Id)
import ISyntax(normITAp)
import ISyntaxUtil(iTAdd, iTMul)
import IType(IType(..))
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
aSizeAdd (ASize a) (ASize b)     = ASize (normITAp (ITAp iTAdd a) b)

aSizeMul :: ASize -> ASize -> ASize
aSizeMul (SizeConst 1) b         = b
aSizeMul a         (SizeConst 1) = a
aSizeMul (ASize a) (ASize b)     = ASize (normITAp (ITAp iTMul a) b)
