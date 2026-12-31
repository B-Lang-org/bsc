-- A shallow sibling must not change a deep reduction at the fuel limit.
module Main (main) where

import Control.Exception (evaluate)
import Control.Monad ((>=>))
import Data.List (foldl')
import qualified Data.Map as M
import Data.Maybe (isJust)
import System.Environment (getEnv)

import ATFRules (atfReduceInType, buildATFRules)
import BinUtil (readImports)
import CSyntax (CPackage(..))
import CType (TISort(..))
import Error (initErrorHandle)
import FlagsDecode (defaultFlags)
import FStringCompat (mkFString)
import ISyntaxUtil (aitBit, itBool, itMaybe, itPair)
import IType (IKind(..), IType(..))
import Id (mkId, mkQId)
import MakeSymTab (mkSymTab)
import Position (noPosition)
import PreIds (idBits)

main :: IO ()
main = do
    flags <- defaultFlags <$> getEnv "BLUESPECDIR"
    errh <- initErrorHandle
    let pkg = CPackage (mkId noPosition (mkFString "Fuel")) (Right []) [] [] [] [] []
    (imports, _, _) <- readImports errh flags M.empty M.empty pkg
    symt <- mkSymTab errh imports
    let rules = buildATFRules flags symt
        size = mkQId noPosition (mkFString "Prelude") (mkFString "SizeOf")
        familyTy = ITCon size (IKFun IKStar IKNum) (TIatf idBits [0] 1)
        short = aitBit (ITAp familyTy itBool)
        nest n = foldl' (\t _ -> itMaybe t) short [1 :: Int .. n]
        -- With 4096 steps, the pair, these wrappers and Bit leave
        -- SizeOf just too little fuel to finish resolving Bits.
        deep = nest 4091
        test t = evaluate (isJust (atfReduceInType rules t))
    mapM_ (test >=> print) [itPair deep short, itPair short deep, itPair deep short, nest 4089]
