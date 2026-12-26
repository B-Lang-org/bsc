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
import Flags(Flags(..), SATFlag(..))
import FlagsDecode(defaultFlags)
import FStringCompat(mkFString)
import Id(Id, mkId)
import ISyntax(fTVars)
import ISyntaxSubst(tSubstBatch)
import ISyntaxUtil(iTAdd, iTSub, iTDiv, iTLog)
import IType(IType(..), IKind(..))
import Position(noPosition)
import PPrint(ppString)
import PreIds(idAdd, idLog, idMul, idDiv, idNumEq)
import Prim(PrimOp(..))
import SizeSolver(SizeConstraint(..), SizeCheckResult(..),
                  checkSizeProvisos, checkSizeComparison, findDefaultSizeParams,
                  evalITypeExact)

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

    -- solveLinearVar & normNumIType
    let kId = mkVar "k"
        tW  = ITVar wId
        tK  = ITVar kId
    assertEq "solveLinearVar k + 4 == w"
             (solveLinearVar kId (ITAp (ITAp iTAdd tK) (ITNum 4)) tW)
             (Just (ITAp (ITAp iTSub tW) (ITNum 4)))
    assertEq "solveLinearVar k + k == w"
             (solveLinearVar kId (ITAp (ITAp iTAdd tK) tK) tW)
             (Just (ITAp (ITAp iTDiv tW) (ITNum 2)))
    assertEq "solveLinearVar unsat w + 1 == w"
             (solveLinearVar wId (ITAp (ITAp iTAdd tW) (ITNum 1)) tW)
             Nothing
    assertEq "normNumIType (w + 1) - 1 == w"
             (normNumIType (ITAp (ITAp iTSub (ITAp (ITAp iTAdd tW) (ITNum 1))) (ITNum 1)))
             tW

    -- SizeSolver exact evaluator and SMT queries under both Yices and STP
    assertEq "evalITypeExact ceiling TDiv 7/2"
             (evalITypeExact M.empty (ITAp (ITAp iTDiv (ITNum 7)) (ITNum 2)))
             (Just 4)
    assertEq "evalITypeExact ceiling TLog 8"
             (evalITypeExact M.empty (ITAp iTLog (ITNum 8)))
             (Just 3)
    assertEq "evalITypeExact ceiling TLog 9"
             (evalITypeExact M.empty (ITAp iTLog (ITNum 9)))
             (Just 4)
    assertEq "evalITypeExact TLog 0 invalid"
             (evalITypeExact M.empty (ITAp iTLog (ITNum 0)))
             Nothing
    assertEq "evalITypeExact TSub underflow invalid"
             (evalITypeExact M.empty (ITAp (ITAp iTSub (ITNum 3)) (ITNum 5)))
             Nothing

    let runSolverSuite lbl flgs = do
          rUnsat <- checkSizeProvisos flgs [SCProviso idAdd [tW, ITNum 1, tW]]
          assertEq (lbl ++ " Add(w,1,w) unsat") rUnsat SCUnsat
          rSat <- checkSizeProvisos flgs [SCProviso idAdd [ITNum 4, ITAp (ITAp iTSub tW) (ITNum 4), tW]]
          assertEq (lbl ++ " Add(4,w-4,w) sat") rSat SCSat
          cPos <- checkSizeComparison flgs [SCGe (ITAp (ITAp iTSub tW) (ITNum 4)) (ITNum 1)]
                                      PrimIntegerEQ (ITAp (ITAp iTSub tW) (ITNum 4)) (ITNum 0)
          assertEq (lbl ++ " w-4>=1 |- w-4==0 is False") cPos (Just False)
          cUnk <- checkSizeComparison flgs [SCGe (ITAp (ITAp iTSub tW) (ITNum 4)) (ITNum 0)]
                                      PrimIntegerEQ (ITAp (ITAp iTSub tW) (ITNum 4)) (ITNum 0)
          assertEq (lbl ++ " w-4>=0 |- w-4==0 is Nothing") cUnk Nothing
          dLog <- findDefaultSizeParams flgs [wId] [SCProviso idLog [tW, ITAp iTLog tW]] [ASize (ITAp iTLog tW)]
          assertEq (lbl ++ " Log default witness w=2") dLog (Right (M.singleton wId 2))
          dLarge <- findDefaultSizeParams flgs [wId] [SCGe tW (ITNum 5000)] [ASize (ITAp (ITAp iTSub tW) (ITNum 5000))]
          assertEq (lbl ++ " SMT binary-search witness w=5001") dLarge (Right (M.singleton wId 5001))
          dMul <- findDefaultSizeParams flgs [wId] [SCProviso idMul [ITNum 3, ITAp (ITAp iTDiv tW) (ITNum 3), tW], SCGe tW (ITNum 5000)] [SizeVar wId]
          assertEq (lbl ++ " SMT divisibility witness w=5001") dMul (Right (M.singleton wId 5001))
          dDiv0 <- findDefaultSizeParams flgs [wId] [SCProviso idDiv [ITNum 8, tW, ITNum 1], SCProviso idNumEq [tW, ITNum 0]] []
          assertEq (lbl ++ " Div by 0 unsat") (either (const True) (const False) dDiv0) True

    runSolverSuite "Yices" ((defaultFlags "") { satBackend = SAT_Yices })
    runSolverSuite "STP"   ((defaultFlags "") { satBackend = SAT_STP })

    putStrLn "ALL ASIZE TESTS PASSED"
