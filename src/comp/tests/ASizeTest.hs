{-# LANGUAGE PatternSynonyms #-}
module Main_asizetest(main) where

import qualified Data.ByteString as B
import qualified Data.Map as M
import qualified Data.Set as S
import System.Exit(exitFailure)

import ASize
import ASyntax(AType(..))
import ASyntaxUtil(sizeToAExpr, aExprToSizeExprIn, isExactPartSelectIn)
import BinData(encode, decode)
import FStringCompat(mkFString)
import Id(Id, mkId)
import ISyntax(fTVars)
import ISyntaxSubst(tSubstBatch)
import IType(IType(..), IKind(..))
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
        sp  = S.fromList [wId, nId]

    -- Concrete arithmetic via normITAp
    assertEq "concrete add"  (aSizeAdd (SizeConst 3) (SizeConst 5)) (SizeConst 8)
    assertEq "concrete sub"  (aSizeSub (SizeConst 9) (SizeConst 4)) (SizeConst 5)
    assertEq "concrete mul"  (aSizeMul (SizeConst 3) (SizeConst 5)) (SizeConst 15)
    assertEq "concrete div"  (aSizeDiv (SizeConst 7) (SizeConst 2)) (SizeConst 4)
    assertEq "concrete log2" (aSizeLog2 (SizeConst 9))              (SizeConst 4)
    assertEq "concrete exp2" (aSizeExp2 (SizeConst 4))              (SizeConst 16)
    assertEq "concrete max"  (aSizeMax (SizeConst 3) (SizeConst 7)) (SizeConst 7)
    assertEq "concrete min"  (aSizeMin (SizeConst 3) (SizeConst 7)) (SizeConst 3)

    -- Identity shortcuts and single-atom cancellation
    assertEq "add 0 left"  (aSizeAdd (SizeConst 0) w) w
    assertEq "add 0 right" (aSizeAdd w (SizeConst 0)) w
    assertEq "sub 0 right" (aSizeSub w (SizeConst 0)) w
    assertEq "mul 1 left"  (aSizeMul (SizeConst 1) w) w
    assertEq "mul 1 right" (aSizeMul w (SizeConst 1)) w
    assertEq "div 1 right" (aSizeDiv w (SizeConst 1)) w
    assertEq "max 0 left"  (aSizeMax (SizeConst 0) w) w
    assertEq "min 0 left"  (aSizeMin (SizeConst 0) w) (SizeConst 0)
    assertEq "(w - 1) + 1 == w"     (aSizeAdd (aSizeSub w (SizeConst 1)) (SizeConst 1)) w
    assertEq "(w + 3) - 1 == w + 2" (aSizeSub (aSizeAdd w (SizeConst 3)) (SizeConst 1)) (aSizeAdd w (SizeConst 2))
    assertEq "(w + 8) - w == 8"     (aSizeSub (aSizeAdd w (SizeConst 8)) w) (SizeConst 8)
    assertEq "w - w == 0"           (aSizeSub w w) (SizeConst 0)
    assertEq "(2 * w) - w == w"     (aSizeSub (aSizeMul (SizeConst 2) w) w) w

    -- Algebraic equality via eqASize
    assertEq "eqASize comm"   (eqASize (aSizeAdd w n) (aSizeAdd n w)) True
    assertEq "eqASize assoc"  (eqASize (aSizeAdd (aSizeAdd w n) (SizeConst 1)) (aSizeAdd w (aSizeAdd n (SizeConst 1)))) True
    assertEq "eqASize distr"  (eqASize (aSizeMul (SizeConst 2) (aSizeAdd w n)) (aSizeAdd (aSizeMul (SizeConst 2) w) (aSizeMul (SizeConst 2) n))) True
    assertEq "eqASize neq"    (eqASize (aSizeAdd w (SizeConst 1)) (aSizeAdd w (SizeConst 2))) False

    -- Concrete Show / PPrint / Ord compatibility with Integer
    assertEq "Show concrete matches Integer"   (show (SizeConst 32)) (show (32 :: Integer))
    assertEq "PPrint concrete matches Integer" (ppString (SizeConst 32)) "32"
    assertEq "Ord concrete matches Integer"    (compare (SizeConst 3) (SizeConst 10)) LT
    assertEq "isConcreteSize concrete"         (isConcreteSize (SizeConst 8)) True
    assertEq "isConcreteSize symbolic"         (isConcreteSize w) False
    assertEq "concreteSize concrete"           (concreteSize (SizeConst 8)) (Just 8)
    assertEq "concreteSize symbolic"           (concreteSize w) Nothing

    -- Existing ISyntax fTVars and tSubstBatch work directly on aSizeToIType
    let symExpr = aSizeAdd (aSizeMul (SizeConst 2) w) n
    assertEq "fTVars on symbolic ASize"
             (fTVars (aSizeToIType symExpr))
             (S.fromList [wId, nId])
    assertEq "tSubstBatch evaluates closed symbolic ASize to ITNum"
             (ASize (tSubstBatch (M.fromList [(wId, ITNum 8), (nId, ITNum 4)]) (aSizeToIType symExpr)))
             (SizeConst 20)

    -- Bin ASize round-trip (concrete tag 0 and symbolic tag 1)
    assertEq "Bin round-trip concrete" (decode (B.pack (encode (SizeConst 42))) :: ASize) (SizeConst 42)
    assertEq "Bin round-trip symbolic" (decode (B.pack (encode symExpr)) :: ASize) symExpr

    -- sizeToAExpr / aExprToSizeExprIn round-tripping
    let roundTrip lbl s =
          case aExprToSizeExprIn sp (sizeToAExpr s) of
            Just s' -> assertEq ("sizeToAExpr round-trip " ++ lbl) (eqASize s s') True
            Nothing -> assertEq ("sizeToAExpr round-trip " ++ lbl) (Nothing :: Maybe ASize) (Just s)
    roundTrip "const" (SizeConst 16)
    roundTrip "var"   w
    roundTrip "add"   (aSizeAdd w n)
    roundTrip "sub"   (aSizeSub w (SizeConst 1))
    roundTrip "mul"   (aSizeMul (SizeConst 3) w)
    roundTrip "div"   (aSizeDiv w (SizeConst 4))
    roundTrip "log2"  (aSizeLog2 w)
    roundTrip "exp2"  (aSizeExp2 n)
    roundTrip "max"   (aSizeMax w n)
    roundTrip "min"   (aSizeMin w n)

    -- Exact part-select predicate
    assertEq "isExactPartSelectIn [w-1:0]"
             (isExactPartSelectIn sp (ATBit w) (sizeToAExpr (aSizeSub w (SizeConst 1))) (sizeToAExpr (SizeConst 0)))
             True
    assertEq "isExactPartSelectIn [w+7:8]"
             (isExactPartSelectIn sp (ATBit w) (sizeToAExpr (aSizeAdd w (SizeConst 7))) (sizeToAExpr (SizeConst 8)))
             True
    assertEq "isExactPartSelectIn mismatch"
             (isExactPartSelectIn sp (ATBit w) (sizeToAExpr w) (sizeToAExpr (SizeConst 0)))
             False

    -- substASizeByName / substITypeSizes
    let nameEnv = M.fromList [("w", 8), ("n", 4)]
    assertEq "substASizeByName concrete eval"
             (substASizeByName nameEnv symExpr)
             (SizeConst 20)
    assertEq "substASizeByName TSub underflow stays unreduced"
             (isConcreteSize (substASizeByName (M.singleton "w" 0) (aSizeSub w (SizeConst 1))))
             False
    assertEq "substASizeByName TExp>=63 stays unreduced"
             (isConcreteSize (substASizeByName (M.singleton "w" 63) (aSizeExp2 w)))
             False
    assertEq "substASizeByName TExp<63 evaluates"
             (substASizeByName (M.singleton "w" 5) (aSizeExp2 w))
             (SizeConst 32)
    assertEq "substITypeSizes respects ITForAll shadowing"
             (substITypeSizes (M.singleton "w" 8) (ITForAll wId IKNum (ITVar wId)))
             (ITForAll wId IKNum (ITVar wId))

    putStrLn "ALL ASIZE TESTS PASSED"
