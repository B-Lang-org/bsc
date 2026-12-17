-- After building bsc, run from the source root with
-- ghc -O2 -rtsopts -isrc/comp -isrc/comp/Libs testsuite/bsc.driver/depend/SCCOrder.hs -o scc-order
-- ./scc-order +RTS -T
module Main where

import Control.Exception (evaluate)
import Control.Monad (unless)
import Data.Word (Word64)
import GHC.Stats (allocated_bytes, getRTSStats)
import System.Mem (performGC)

import SCC (Graph, getCycles, scc, tsort)

chain :: Int -> Graph Int
chain n = [(i, [i+1]) | i <- [1..n-1]] ++ [(n, [])]

chainBytes :: Int -> IO Word64
chainBytes n = do
    performGC
    before <- getRTSStats
    ok <- evaluate (scc (chain n) == map (:[]) [n,n-1..1])
    unless ok (fail "wrong component order on a chain")
    performGC
    after <- getRTSStats
    return (allocated_bytes after - allocated_bytes before)

main :: IO ()
main = do
    let graph = [(1,[2,3]), (2,[4]), (3,[4]), (4,[])] :: Graph Int
        cyclic = [(1,[2]), (2,[1,3]), (3,[3])] :: Graph Int
    unless (scc graph == [[4],[2],[3],[1]] &&
            tsort (chain 4) == Right [4,3,2,1] &&
            getCycles cyclic == [[3],[1,2]] &&
            tsort cyclic == Left [[3],[1,2]]) $
        fail "wrong dependency or cycle order"

    -- Repeatedly appending the descendants makes doubling the chain
    -- cost about four times as much, even though each node is visited once.
    small <- chainBytes 4096
    large <- chainBytes 8192
    unless (small > 0 && large < 3 * small) $
        fail ("unexpected chain allocations " ++ show (small, large))
