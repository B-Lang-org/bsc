-- MapTurns.lookupTurns and MapTurns.insertTurns must behave as M.lookup and
-- M.insert of Data.Map.Strict: the same values and the same tree, node for
-- node.  This is the test to run before MapTurns is allowed to replay its
-- path with another containers version, and on a host with another word
-- size.
module Main (main) where

import Control.Exception (SomeException, evaluate, try)
import Control.Monad (unless)
import qualified Data.Map.Internal as MI
import qualified Data.Map.Strict as M
import System.Exit (exitFailure)

import MapTurns (Found(..), lookupTurns, insertTurns)

type Tree = M.Map Int Int

sameTree :: Tree -> Tree -> Bool
sameTree MI.Tip MI.Tip = True
sameTree (MI.Bin s1 k1 v1 l1 r1) (MI.Bin s2 k2 v2 l2 r2) =
    s1 == s2 && k1 == k2 && v1 == v2 && sameTree l1 l2 && sameTree r1 r2
sameTree _ _ = False

-- One lookup-or-insert of k through MapTurns.
viaTurns :: Int -> Tree -> Tree
viaTurns k m =
    case lookupTurns k m of
      Found _ -> m
      Missing turns depth -> insertTurns turns depth k (7 * k) m

-- The same through M.lookup and M.insert.
viaInsert :: Int -> Tree -> Tree
viaInsert k m = maybe (M.insert k (7 * k) m) (const m) (M.lookup k m)

-- Both ways over a key sequence.  The two trees are compared before every
-- key whose index is a multiple of 'every', and at the end.
agree :: Int -> [Int] -> Bool
agree every = go 0 M.empty M.empty
  where go :: Int -> Tree -> Tree -> [Int] -> Bool
        go _ a b [] = sameTree a b && M.valid a && all (hit a) (M.keys b)
        go i a b (k : ks)
          | i `mod` every == 0 && not (sameTree a b) = False
          | otherwise = let a' = viaTurns k a
                            b' = viaInsert k b
                        in  a' `seq` b' `seq` go (i + 1) a' b' ks
        hit a k = case lookupTurns k a of
                    Found v -> v == 7 * k
                    Missing _ _ -> False

-- Keys with repeats, so that hits and misses mix.
scrambled :: Int -> [Int]
scrambled n = take n (map (`mod` (n `div` 2)) (iterate (\x -> (x * 1103515245 + 12345) `mod` 2147483648) 1))

-- The smallest balanced map whose rightmost path has h nodes: the previous
-- one on the right, and on the left the smallest subtree the balance rule
-- allows (the larger side is at most 3 times the smaller).  Keys are even,
-- from lo on; the result also gives the next unused even key.
deepMap :: Int -> Int -> (Tree, Int)
deepMap 0 lo = (MI.Tip, lo)
deepMap h lo =
    let nr = deepSize (h - 1)
        nl = if nr <= 1 then 0 else (nr + 2) `div` 3
        l = M.fromDistinctAscList [ (k, k) | i <- [0 .. nl - 1], let k = lo + 2 * i ]
        root = lo + 2 * nl
        (r, next) = deepMap (h - 1) (root + 2)
    in  (MI.Bin (nl + 1 + nr) root root l r, next)

deepSize :: Int -> Int
deepSize 0 = 0
deepSize h = let nr = deepSize (h - 1)
              in  (if nr <= 1 then 0 else (nr + 2) `div` 3) + 1 + nr

-- The number of nodes on the rightmost path.
rightPath :: Tree -> Int
rightPath MI.Tip = 0
rightPath (MI.Bin _ _ _ _ r) = 1 + rightPath r

-- Misses in a deep map: the key above all keys (every turn goes right) and
-- odd keys just below it (deep paths that end with left turns).
deepOk :: Int -> Bool
deepOk h =
    let (m, next) = deepMap h 0
        one k = case lookupTurns k m of
                  Found _ -> False
                  Missing turns depth ->
                    let m1 = insertTurns turns depth k k m
                    in  sameTree m1 (M.insert k k m) && M.valid m1 && M.lookup k m1 == Just k
    in  M.valid m && M.size m == deepSize h && rightPath m == h
        && all one (next : [next - 1, next - 3 .. next - 13])

-- A right-leaning chain of n nodes.  It is not balanced; it only serves to
-- reach the depth where insertTurns stops replaying and calls M.insert.
chainOk :: Int -> Bool
chainOk n =
    let m = foldr (\i r -> MI.Bin (n - i) i i MI.Tip r) MI.Tip [0 .. n - 1]
    in  case lookupTurns n m of
          Found _ -> False
          Missing turns depth -> rightPath m == n && sameTree (insertTurns turns depth n n m) (M.insert n n m)

-- Whether evaluating the map fails.
fails :: Tree -> IO Bool
fails m = either (const True) (const False) <$> (try (evaluate m) :: IO (Either SomeException Tree))

check :: String -> Bool -> IO Bool
check what ok = do
    putStrLn (what ++ ": " ++ (if ok then "ok" else "FAILED"))
    return ok

main :: IO ()
main = do
    let short = 300
        long = 20000
    r1 <- check "short sequences, compared after every key"
            (all (agree 1) [[1 .. short], [short, short - 1 .. 1], scrambled (4 * short)])
    r2 <- check "long sequences, compared after every 997 keys"
            (all (agree 997) [[1 .. long], [long, long - 1 .. 1], scrambled (4 * long)])
    r3 <- check "misses at depths 30 to 35 of a balanced map" (all deepOk [30 .. 35])
    r4 <- check "chains of 60 to 70 nodes" (all chainOk [60 .. 70])
    let m = M.fromList [ (k, k) | k <- [1 .. short] ]
    viaM <- fails (M.insert (short + 1) undefined m)
    viaT <- case lookupTurns (short + 1) m of
              Missing turns depth -> fails (insertTurns turns depth (short + 1) undefined m)
              Found _ -> return False
    r5 <- check "an undefined value is forced, as in M.insert" (viaM && viaT)
    unless (and [r1, r2, r3, r4, r5]) exitFailure
    putStrLn "MapTurns: ok"
