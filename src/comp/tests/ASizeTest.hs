{-# LANGUAGE PatternSynonyms #-}
module Main_asizetest(main) where

import qualified Data.ByteString as B
import qualified Data.Map as M
import qualified Data.Set as S
import System.Exit(exitFailure)

import ASize
import ASyntax(AType(..), pattern ATBitC, AExpr(..), AAbstractInput(..),
               aTInout_, defaultAId, ppeString, defContext)
import ASyntaxUtil(ATypeC(..), isZeroSizedAType)
import BinData(encode, decode)
import FStringCompat(mkFString)
import GenABin()  -- the Bin instance of AAbstractInput
import Id(Id, mkId)
import IntLit(ilDec, ilHex, ilSizedHex)
import ISyntax(fTVars)
import ISyntaxSubst(tSubstBatch)
import IType(IType(..))
import Position(noPosition)
import PPrint(ppString)

mkVar :: String -> Id
mkVar s = mkId noPosition (mkFString s)

assertEq :: (Eq a, Show a) => String -> a -> a -> IO ()
assertEq name actual expected =
    if actual == expected
    then putStrLn ("PASS: " ++ name)
    else do
      putStrLn ("FAIL: " ++ name)
      putStrLn ("  expected: " ++ show expected)
      putStrLn ("  actual:   " ++ show actual)
      exitFailure

main :: IO ()
main = do
    let wId = mkVar "w"
        nId = mkVar "n"
        w   = SizeVar wId
        n   = SizeVar nId

    -- Concrete arithmetic via normITAp
    assertEq "concrete add" (aSizeAdd (SizeConst 3) (SizeConst 5)) (SizeConst 8)
    assertEq "concrete mul" (aSizeMul (SizeConst 3) (SizeConst 5)) (SizeConst 15)

    -- Identity shortcuts
    assertEq "add 0 left"  (aSizeAdd (SizeConst 0) w) w
    assertEq "add 0 right" (aSizeAdd w (SizeConst 0)) w
    assertEq "mul 1 left"  (aSizeMul (SizeConst 1) w) w
    assertEq "mul 1 right" (aSizeMul w (SizeConst 1)) w

    -- Concrete Show / PPrint / Ord compatibility with Integer
    assertEq "Show concrete matches Integer"   (show (SizeConst 32)) (show (32 :: Integer))
    assertEq "PPrint concrete matches Integer" (ppString (SizeConst 32)) "32"
    assertEq "Ord concrete matches Integer"    (compare (SizeConst 3) (SizeConst 10)) LT
    assertEq "isConcreteSize concrete"         (isConcreteSize (SizeConst 8)) True
    assertEq "isConcreteSize symbolic"         (isConcreteSize w) False
    assertEq "concreteSize concrete"           (concreteSize (SizeConst 8)) (Just 8)
    assertEq "concreteSize symbolic"           (concreteSize w) Nothing

    -- Multiplying by zero gives zero, also for a symbolic size
    assertEq "mul 0 left"  (aSizeMul (SizeConst 0) w) (SizeConst 0)
    assertEq "mul 0 right" (aSizeMul w (SizeConst 0)) (SizeConst 0)

    -- A sum is folded from the left, and a long list needs no stack
    assertEq "sum of no sizes"  (aSizeSum []) (SizeConst 0)
    assertEq "sum of constants" (aSizeSum (map SizeConst [3, 5, 8])) (SizeConst 16)
    assertEq "sum drops zeros"  (aSizeSum [SizeConst 0, w, SizeConst 0]) w
    assertEq "sum is folded from the left"
             (aSizeSum [w, SizeConst 2, SizeConst 3])
             (aSizeAdd (aSizeAdd w (SizeConst 2)) (SizeConst 3))
    assertEq "sum of a long list"
             (aSizeSum (replicate 2000000 (SizeConst 1))) (SizeConst 2000000)
    assertEq "size of a tuple is the sum of its fields"
             (aSize (ATTuple [ATBit w, ATBitC 2, ATBitC 3]))
             (aSizeSum [w, SizeConst 2, SizeConst 3])

    -- A symbolic size: Show, PPrint, and a sum with a constant
    let wPlus3 = aSizeAdd w (SizeConst 3)
    assertEq "Show symbolic is an application" (showsPrec 11 w "") ("(" ++ show w ++ ")")
    assertEq "PPrint symbolic variable"        (ppString w) "w"
    assertEq "symbolic plus constant is symbolic" (isConcreteSize wPlus3) False
    assertEq "symbolic plus constant evaluates"
             (ASize (tSubstBatch (M.fromList [(wId, ITNum 8)]) (aSizeToIType wPlus3)))
             (SizeConst 11)

    -- Sizes of types with a symbolic width
    assertEq "aSize of a symbolic bit type"           (aSize (ATBit w)) w
    assertEq "a symbolic width is not known to be 0"  (isZeroSizedAType (ATBit w)) False
    assertEq "a constant width of 0 is zero-sized"    (isZeroSizedAType (ATBitC 0)) True

    -- A literal of symbolic width prints as its value and its type
    let symLit = ASInt defaultAId (ATBit w)
    assertEq "PPrint symbolic hex literal"      (ppString (symLit (ilHex 0)))        "('h0 :: Bit w)"
    assertEq "PPrint symbolic decimal literal"  (ppString (symLit (ilDec 5)))        "(5 :: Bit w)"
    assertEq "PPrint symbolic sized literal"    (ppString (symLit (ilSizedHex 8 0))) "('h0 :: Bit w)"
    assertEq "PPrint symbolic negative literal" (ppString (symLit (ilHex (-1))))     "(-'h1 :: Bit w)"
    assertEq "PPrintExpand symbolic literal"    (ppeString [] defContext (symLit (ilHex 0))) "('h0 :: Bit w)"
    assertEq "PPrint constant literal"          (ppString (ASInt defaultAId (ATBitC 8) (ilHex 0))) "8'h0"
    assertEq "PPrint brackets a size expression of an abstract type"
             (ppString (aTInout_ wPlus3))
             ("ABSTRACT:  Prelude.Inout_ (" ++ ppString wPlus3 ++ ")")

    -- Existing ISyntax fTVars and tSubstBatch work directly on aSizeToIType
    let symExpr = aSizeAdd (aSizeMul (SizeConst 2) w) n
    assertEq "fTVars on symbolic ASize"
             (fTVars (aSizeToIType symExpr))
             (S.fromList [wId, nId])
    assertEq "tSubstBatch evaluates closed symbolic ASize to ITNum"
             (ASize (tSubstBatch (M.fromList [(wId, ITNum 8), (nId, ITNum 4)]) (aSizeToIType symExpr)))
             (SizeConst 20)

    -- Bin ASize round-trip (concrete tag 0 and symbolic tag 1)
    assertEq "Bin constant is tag 0 and the Integer" (encode (SizeConst 42)) (0 : encode (42 :: Integer))
    assertEq "Bin zero is tag 0 and the Integer"     (encode (SizeConst 0))  (0 : encode (0 :: Integer))
    assertEq "Bin symbolic starts with tag 1"        (take 1 (encode w)) [1]
    let sizedTypes = ATTuple [ ATBit w, ATBit w, ATBitC 0, ATString (Just n), ATString Nothing
                             , ATArray n (ATBit w), aTInout_ wPlus3, ATReal ]
    assertEq "Bin round-trip of types that hold sizes"
             (decode (B.pack (encode sizedTypes)) :: AType) sizedTypes
    let inoutArgs = [AAI_Inout wId wPlus3, AAI_Inout nId (SizeConst 8)]
    assertEq "Bin round-trip of Inout arguments"
             (decode (B.pack (encode inoutArgs)) :: [AAbstractInput]) inoutArgs
    assertEq "Bin round-trip concrete" (decode (B.pack (encode (SizeConst 42))) :: ASize) (SizeConst 42)
    assertEq "Bin round-trip symbolic" (decode (B.pack (encode symExpr)) :: ASize) symExpr

    putStrLn "ALL ASIZE TESTS PASSED"
