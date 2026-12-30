-- Exercise conversion without first solving the same goal in type checking.
module Main (main) where

import Data.List (foldl')
import qualified Data.Map as M
import System.Environment (getEnv)

import BinUtil (readImports)
import CSyntax (CImport(..), CPackage(..))
import CType (Type(..), TyCon(..))
import Error (initErrorHandle)
import FlagsDecode (defaultFlags)
import FStringCompat (mkFString)
import IConv (iConvT)
import IType (IType(..))
import Id (mkId, mkQId)
import MakeSymTab (mkSymTab)
import Position (noPosition)
import SymTab (TypeInfo(..), findType)
import Type (tBool)

main :: IO ()
main = do
    flags <- defaultFlags <$> getEnv "BLUESPECDIR"
    errh <- initErrorHandle
    let src = mkFString "ATFSharedContext"
        imp = CImpId False (mkId noPosition src)
        pkg = CPackage (mkId noPosition (mkFString "Conversion")) (Right []) [imp] [] [] [] []
    (imports, _, _) <- readImports errh flags M.empty M.empty pkg
    symt <- mkSymTab errh imports
    let ty name =
            let i = mkQId noPosition src (mkFString name)
            in case findType symt i of
                   Just info -> pure (TCon (TyCon i (Just (ti_kind info)) (ti_sort info)))
                   Nothing -> fail ("missing type " ++ name)
    box <- ty "Box"
    depth <- ty "DepthOf"
    let nest = foldl' (\t _ -> TAp box t) tBool [1 :: Int .. 40]
    print (iConvT flags symt (TAp depth nest) == ITNum 40)
