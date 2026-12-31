{-# LANGUAGE PatternSynonyms #-}
module Main_asizetest(main) where

import qualified Data.ByteString as B
import qualified Data.Map as M
import qualified Data.Set as S
import System.Exit(exitFailure)

import ASize
import ASyntax(AType(..), pattern ATBitC, AExpr(..), AAbstractInput(..),
               aTInout_, defaultAId, ppeString, defContext)
import ASyntaxUtil(ATypeC(..), isZeroSizedAType, sizeToAExpr, aExprToSizeExprIn,
                   isExactPartSelectIn)
import BinData(encode, decode)
import Flags(Flags(..), SATFlag(..))
import FlagsDecode(defaultFlags)
import FStringCompat(mkFString)
import GenABin()  -- the Bin instance of AAbstractInput
import Id(Id, mkId)
import IntLit(ilDec, ilHex, ilSizedHex)
import ISyntax(fTVars)
import ISyntaxSubst(tSubstBatch)
import ISyntaxUtil(iTAdd, iTSub, iTMul, iTDiv, iTLog, iTExp)
import IType(IType(..), IKind(..))
import Position(noPosition)
import PPrint(ppString)
import PreIds(idAdd, idLog, idMul, idDiv, idNumEq)
import Prim(PrimOp(..))
import SizeSolver(SizeCheckResult(..),
                  checkSizeProvisos, checkSizeComparison, checkSizeComparisonAnyVars,
                  findDefaultSizeParams)
import qualified STP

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
    assertEq "substASizeByName TExp>=64 stays unreduced"
             (isConcreteSize (substASizeByName (M.singleton "w" 64) (aSizeExp2 w)))
             False
    assertEq "substASizeByName TExp 63 evaluates"
             (substASizeByName (M.singleton "w" 63) (aSizeExp2 w))
             (SizeConst (2 ^ (63 :: Integer)))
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

    -- solveLinearVar keeps the terms in the order of the equation, whatever
    -- the order in which the names were made (zz_late is made first here)
    let lateId  = mkVar "zz_late"
        earlyId = mkVar "aa_early"
        tLate   = ITVar lateId
        tEarly  = ITVar earlyId
        tAdd a b = ITAp (ITAp iTAdd a) b
        tSub a b = ITAp (ITAp iTSub a) b
        tMul a b = ITAp (ITAp iTMul a) b
        tExp a   = ITAp iTExp a
    assertEq "solveLinearVar term order 1"
             (solveLinearVar kId (tAdd tK (ITNum 1)) (tAdd tEarly (tAdd tLate (ITNum 1))))
             (Just (tAdd tEarly tLate))
    assertEq "solveLinearVar term order 2"
             (solveLinearVar kId (tAdd tK (ITNum 1)) (tAdd tLate (tAdd tEarly (ITNum 1))))
             (Just (tAdd tLate tEarly))
    assertEq "solveLinearVarNoDiv k + k == w"
             (solveLinearVarNoDiv kId (tAdd tK tK) tW)
             Nothing
    assertEq "solveLinearVarNoDiv early + k == late"
             (solveLinearVarNoDiv kId (tAdd tEarly tK) tLate)
             (Just (tSub tLate tEarly))
    assertEq "eqASize under TLog"
             (eqASize (ASize (ITAp iTLog tW))
                      (ASize (ITAp iTLog (tSub (tAdd tW (ITNum 4)) (ITNum 4)))))
             True

    let ge1 t = SCGe t (ITNum 1)
        two30 = 1073741824
        runSolverSuite lbl flgs = do
          rUnsat <- checkSizeProvisos flgs [SCProviso idAdd [tW, ITNum 1, tW]]
          assertEq (lbl ++ " Add(w,1,w) unsat") rUnsat SCUnsat
          rSat <- checkSizeProvisos flgs [SCProviso idAdd [ITNum 4, tSub tW (ITNum 4), tW]]
          assertEq (lbl ++ " Add(4,w-4,w) sat") rSat SCSat
          cPos <- checkSizeComparison flgs [SCGe (tSub tW (ITNum 4)) (ITNum 1)]
                                      PrimIntegerEQ (tSub tW (ITNum 4)) (ITNum 0)
          assertEq (lbl ++ " w-4>=1 |- w-4==0 is False") cPos (Just False)
          cUnk <- checkSizeComparison flgs [SCGe (tSub tW (ITNum 4)) (ITNum 0)]
                                      PrimIntegerEQ (tSub tW (ITNum 4)) (ITNum 0)
          assertEq (lbl ++ " w-4>=0 |- w-4==0 is Nothing") cUnk Nothing

          -- values that do not fit 32 bits
          rBig <- checkSizeProvisos flgs [SCProviso idAdd [ITNum two30, tSub tW (ITNum two30), tW],
                                          SCProviso idAdd [ITNum 8, tSub tW (ITNum 8), tW]]
          assertEq (lbl ++ " w >= 2^30 and w >= 8 sat") rBig SCSat
          rExp <- checkSizeProvisos flgs [SCGe tW (ITNum 32), SCProviso idLog [tExp tW, tW]]
          assertEq (lbl ++ " w >= 32, Log(2^w, w) sat") rExp SCSat
          rSq <- checkSizeProvisos flgs [SCGe tW (ITNum 65536), ge1 (tMul tW tW)]
          assertEq (lbl ++ " w >= 65536, w*w >= 1 sat") rSq SCSat
          cFree <- checkSizeComparison flgs [SCProviso idMul [ITNum two30, tW, tMul (ITNum two30) tW]]
                                       PrimIntegerLT tW (ITNum 4)
          assertEq (lbl ++ " Mul(2^30,w,p) |- w < 4 is Nothing") cFree Nothing
          cExp <- checkSizeComparison flgs [SCGe tW (ITNum 32)] PrimIntegerEQ (tExp tW) (ITNum 3)
          assertEq (lbl ++ " w >= 32 |- 2^w == 3 is False") cExp (Just False)
          cExpBig <- checkSizeComparison flgs [SCGe tW (ITNum 40)] PrimIntegerLT (ITNum 4294967296) (tExp tW)
          assertEq (lbl ++ " w >= 40 |- 2^32 < 2^w is True") cExpBig (Just True)
          cMul <- checkSizeComparison flgs [ge1 tW] PrimIntegerLE
                                      (tMul (tMul tW (ITNum 65536)) (ITNum 65536)) (ITNum 65536)
          assertEq (lbl ++ " w >= 1 |- w*2^32 <= 2^16 is False") cMul (Just False)
          cLog <- checkSizeComparison flgs [ge1 tW] PrimIntegerLE (ITAp iTLog (tExp tW)) (ITNum 31)
          assertEq (lbl ++ " w >= 1 |- Log(2^w) <= 31 is Nothing") cLog Nothing
          -- a difference that can be below zero has no value there
          cSubFree <- checkSizeComparison flgs [ge1 tW] PrimIntegerLT (tSub tW (ITNum 4)) (ITNum 0)
          assertEq (lbl ++ " w >= 1 |- w-4 < 0 is Nothing") cSubFree Nothing
          cSubOK <- checkSizeComparison flgs [SCGe tW (ITNum 4)] PrimIntegerLT (tSub tW (ITNum 4)) (ITNum 0)
          assertEq (lbl ++ " w >= 4 |- w-4 < 0 is False") cSubOK (Just False)
          -- a divisor that the provisos allow to be zero
          cDivFree <- checkSizeComparisonAnyVars flgs [SCProviso idMul [tW, tK, tLate]]
                                                 PrimIntegerLE (ITNum 1) tW
          assertEq (lbl ++ " Mul(w,k,p) |- 1 <= w is Nothing") cDivFree Nothing
          cDivPos <- checkSizeComparisonAnyVars flgs [SCProviso idMul [tW, tK, tLate],
                                                      SCProviso idAdd [ITNum 1, tEarly, tW]]
                                                PrimIntegerLE (ITNum 1) tW
          assertEq (lbl ++ " Mul(w,k,p), Add(1,a,w) |- 1 <= w is True") cDivPos (Just True)

          dLog <- findDefaultSizeParams flgs [wId] [SCProviso idLog [tW, ITAp iTLog tW], ge1 (ITAp iTLog tW)]
          assertEq (lbl ++ " Log default witness w=2") dLog (Just (M.singleton wId 2))
          dLarge <- findDefaultSizeParams flgs [wId] [SCGe tW (ITNum 5000), ge1 (tSub tW (ITNum 5000))]
          assertEq (lbl ++ " SMT binary-search witness w=5001") dLarge (Just (M.singleton wId 5001))
          dMul <- findDefaultSizeParams flgs [wId] [SCProviso idMul [ITNum 3, ITAp (ITAp iTDiv tW) (ITNum 3), tW],
                                                    SCGe tW (ITNum 5000), ge1 tW]
          assertEq (lbl ++ " SMT divisibility witness w=5001") dMul (Just (M.singleton wId 5001))
          dHuge <- findDefaultSizeParams flgs [wId] [ge1 (tSub tW (ITNum 3000000000))]
          assertEq (lbl ++ " witness above 2^31") dHuge (Just (M.singleton wId 3000000001))
          dZero <- findDefaultSizeParams flgs [wId] [SCProviso idAdd [tW, ITNum 0, ITNum 0]]
          assertEq (lbl ++ " forced zero witness") dZero (Just (M.singleton wId 0))
          let div0 = [SCProviso idDiv [ITNum 8, tW, ITNum 1], SCProviso idNumEq [tW, ITNum 0]]
          rDiv0 <- checkSizeProvisos flgs div0
          assertEq (lbl ++ " Div by 0 unsat") rDiv0 SCUnsat
          dDiv0 <- findDefaultSizeParams flgs [wId] div0
          assertEq (lbl ++ " Div by 0 has no witness") dDiv0 Nothing

    runSolverSuite "Yices" ((defaultFlags "") { satBackend = SAT_Yices })
    -- A build with STP_STUB=1 has no STP library: its stub answers every query
    -- with the same value.
    hasSTP <- STP.checkVersion
    if hasSTP
      then runSolverSuite "STP" ((defaultFlags "") { satBackend = SAT_STP })
      else putStrLn "SKIP: STP (the library is a stub)"

    putStrLn "ALL ASIZE TESTS PASSED"
