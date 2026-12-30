-- A value may occur first in a stripped signature or first in a kept body.
module Main (main) where

import Control.Monad (unless)
import qualified Data.ByteString.Lazy as BL

import BinData (Bin(..), decodeStrict, encodeV2Strip, keepPositions)
import CType (Type(..), TyVar(..), Kind(..))
import FStringCompat (mkFString)
import Id (Id, IdProp(..), getIdPosition, getIdProps, mkId, setIdProps)
import Position (Position(..), noPosition)

data Mixed = Mixed Bool [Id] [Type] [Id] [Type]

instance Bin Mixed where
    writeBytes (Mixed first is ts js us) = do
        toBin first
        let block kept ids tys =
                let out = toBin ids >> toBin tys
                in if kept then keepPositions out else out
        block first is ts
        block (not first) js us
    readBytes = Mixed <$> fromBin <*> fromBin <*> fromBin <*> fromBin <*> fromBin

withPosition :: Int -> [Id]
withPosition n =
    let ident = mkId noPosition (mkFString "x")
        pos = Position (mkFString "Source.bs") n 7 False
        src = mkId pos (mkFString "x")
    in [setIdProps ident [IdPInlinedPositions [pos]],
        setIdProps ident [IdP_TypeJoin ident src]]

line :: Id -> Maybe Int
line i = case getIdProps i of
    [IdPInlinedPositions [p]] -> Just (pos_line p)
    [IdP_TypeJoin _ j] -> Just (pos_line (getIdPosition j))
    _ -> Nothing

check :: Bool -> IO ()
check first = do
    let block kept n = withPosition 11 ++ withPosition (if kept then 11 else n)
        vars = map (\i -> TVar (TyVar i 0 KStar))
        write n = let a = block first n
                      b = block (not first) n
                  in fst <$> encodeV2Strip (Just (const True)) (Mixed first a (vars a) b (vars b))
        observe is ts = map line is ++ [line i | TVar (TyVar i _ _) <- ts]
        want kept = replicate 8 (Just (if kept then 11 else -1))
    bs <- write 11
    moved <- write 14
    let Mixed _ is ts js us = decodeStrict (BL.toStrict bs)
    unless (observe is ts == want first && observe js us == want (not first)) $
        putStrLn ("Position mode leaked " ++ show (first, observe is ts, observe js us))
    unless (bs == moved) $ putStrLn ("Stripped line changed bytes " ++ show first)

main :: IO ()
main = do
    mapM_ check [True, False]
    putStrLn "done"
