-- Verify that ATFRules checks ground instance contexts instead of
-- accepting unsatisfied ground predicates, while fast-pathing valid
-- ground contexts and incoherent output fall-through.
module Main (main) where

import qualified Data.Map as M
import System.Environment (getEnv)

import ATFRules (atfReduceGroundApp, atfReduceInType, buildATFRules)
import BinUtil (readImports)
import CSyntax (CImport(..), CPackage(..))
import CType (Type(..), TyCon(..))
import Error (initErrorHandle)
import FlagsDecode (defaultFlags)
import FStringCompat (mkFString)
import IConv (iConvT)
import ISyntaxUtil (itBool, itMaybe)
import IType (IKind(..), IType(..))
import Id (mkId, mkQId)
import MakeSymTab (mkSymTab)
import Position (noPosition)
import SymTab (TypeInfo(..), findType)

main :: IO ()
main = do
    flags <- defaultFlags <$> getEnv "BLUESPECDIR"
    errh <- initErrorHandle
    let src = mkFString "ATFIncoherentCtx"
        imp = CImpId False (mkId noPosition src)
        pkg = CPackage (mkId noPosition (mkFString "GroundCtx")) (Right []) [imp] [] [] [] []
    (imports, _, _) <- readImports errh flags M.empty M.empty pkg
    symt <- mkSymTab errh imports
    let rules = buildATFRules flags symt
        ty q name =
            let i = mkQId noPosition (mkFString q) (mkFString name)
            in case findType symt i of
                 Just info -> pure (i, ti_kind info, ti_sort info)
                 Nothing   -> fail ("missing type " ++ q ++ "." ++ name)
        atfCon name = do
            (i, _, so) <- ty "ATFIncoherentCtx" name
            pure (i, so, ITCon i (IKFun IKStar IKNum) so)
        cTy q name = do
            (i, k, so) <- ty q name
            pure (TCon (TyCon i (Just k) so))
    (uId, _, uSort) <- ty "Prelude" "UInt"
    (boxId, _, boxSort) <- ty "ATFIncoherentCtx" "Box"
    let itUInt n = ITAp (ITCon uId (IKFun IKNum IKStar) uSort) (ITNum n)
        itBox    = ITAp (ITCon boxId (IKFun IKStar IKStar) boxSort)
        maybeU8  = itMaybe (itUInt 8)
        maybeB   = itMaybe itBool
        boxMaybeB = itBox maybeB

    -- Unsatisfied ground contexts must return Nothing (never commit to
    -- the failing instance or evaluate to 8).
    (_, _, badIncoh) <- atfCon "BadIncohWidth"
    (_, _, badGuard) <- atfCon "BadGuardWidth"
    (_, _, badBits)  <- atfCon "BadBitsWidth"
    (_, _, badDiv)   <- atfCon "BadDivWidth"
    (rId, rSo, routeCon) <- do
        (i, _, so) <- ty "ATFIncoherentCtx" "RouteWidth"
        pure (i, so, ITCon i (IKFun IKStar (IKFun IKStar IKNum)) so)

    print (atfReduceInType rules (ITAp badIncoh maybeB))
    print (atfReduceInType rules (ITAp badGuard maybeU8))
    print (atfReduceInType rules (ITAp badBits maybeU8))
    print (atfReduceInType rules (ITAp badDiv itBool))
    let badRoute = ITAp (ITAp routeCon (itUInt 4)) (itUInt 4)
    print (atfReduceGroundApp rules badRoute rId rSo [itUInt 4, itUInt 4])

    -- Valid ground contexts and incoherent fall-through fast-path in ATFRules.
    (_, _, wrapCon) <- atfCon "WrapWidth"
    (_, _, chkCon)  <- atfCon "CheckedWidth"
    print (atfReduceInType rules (ITAp badIncoh (itUInt 8)) == Just (ITNum 16))
    print (atfReduceInType rules (ITAp (ITAp routeCon maybeB) itBool) == Just (ITNum 16))
    print (atfReduceInType rules (ITAp wrapCon boxMaybeB) == Just (ITNum 16))
    print (atfReduceInType rules (ITAp chkCon boxMaybeB) == Just (ITNum 12))

    -- Unsatisfied incoherent context Choose (Maybe Bool) (UInt 8) via Checked
    -- on UInt 8 (neither Choose nor Guard holds) also returns Nothing.
    print (atfReduceInType rules (ITAp chkCon (itBox (itUInt 8))))

    -- iConvT agrees with ATFRules on both reduced and unreduced applications.
    cBadIncoh <- cTy "ATFIncoherentCtx" "BadIncohWidth"
    cWrap     <- cTy "ATFIncoherentCtx" "WrapWidth"
    cBox      <- cTy "ATFIncoherentCtx" "Box"
    cMaybe    <- cTy "Prelude" "Maybe"
    cBool     <- cTy "Prelude" "Bool"
    let cMaybeB = TAp cMaybe cBool
    print (iConvT flags symt (TAp cBadIncoh cMaybeB) == ITAp badIncoh maybeB)
    print (iConvT flags symt (TAp cWrap (TAp cBox cMaybeB)) == ITNum 16)
