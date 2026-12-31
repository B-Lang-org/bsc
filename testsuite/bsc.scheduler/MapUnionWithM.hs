-- After building bsc, run from the source root with
-- runghc -isrc/comp -isrc/comp/Libs -isrc/comp/GHC/posix -isrc/Parsec testsuite/bsc.scheduler/MapUnionWithM.hs
module Main (main) where

import Control.Monad (forM_, unless)
import Control.Monad.State.Strict (State, modify, runState)
import Data.List (subsequences)
import qualified Data.Map as M

import Util (map_insertManyWithM, map_unionWithM)

-- Equal keys can carry different information, such as a source position.
data Key = Key Int Char

instance Eq Key where
  Key a _ == Key b _ = a == b

instance Ord Key where
  compare (Key a _) (Key b _) = compare a b

type Calls = State [(String, String)]

merge :: String -> String -> Calls String
merge a b = do
  modify ((a, b) :)
  pure (a ++ "+" ++ b)

-- Observe the surviving key as well as the values and the order of effects.
observe :: Calls (M.Map Key String) -> ([(Int, Char, String)], [(String, String)])
observe act =
  let (m, calls) = runState act []
  in  ([(n, side, v) | (Key n side, v) <- M.toList m], reverse calls)

mapOf :: Char -> [Int] -> M.Map Key String
mapOf side ns = M.fromList [(Key n side, side : show n) | n <- ns]

main :: IO ()
main = do
  let sets = subsequences [1 .. 5]
  forM_ sets $ \l ->
    forM_ sets $ \r -> do
      let left = mapOf 'L' l
          right = mapOf 'R' r
          expected = observe (map_insertManyWithM merge (M.toList right) left)
          actual = observe (map_unionWithM merge left right)
      unless (actual == expected) $
        fail ("map_unionWithM " ++ show (l, r) ++ " expected " ++ show expected
              ++ " but got " ++ show actual)
