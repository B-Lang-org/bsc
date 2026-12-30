module Main_generateordtest(main) where

import Control.Monad(unless)
import Verilog

check :: String -> Bool -> IO ()
check label ok = do
    unless ok (fail label)
    putStrLn ("PASS: " ++ label)

main :: IO ()
main = do
    let i = mkVId "i"
        label = mkVId "loop"
        lo = VEConst 0
        hi = VEConst 1
        bodies = [[], [VMStmt False (VSeq [])]]
        loops = [ VMGenerateFor i a b label body
                | a <- [lo, hi], b <- [lo, hi], body <- bodies ]
        conds = [ VMGenerateIf c label yes other no
                | c <- [lo, hi], yes <- bodies, other <- [Nothing, Just i], no <- bodies ]
        lhs = [VLId i, VLSub (VLId i) lo, VLIndexedPartSelect (VLId i) hi lo]
        nodes = loops ++ conds ++ [VMGenvar i] ++ [VMAssign x lo | x <- lhs]
        pairs = [(x, y) | x <- nodes, y <- nodes]
    check "generate payloads participate in equality"
          (and [ (compare x y == EQ) == (x == y) | (x, y) <- pairs ])
    check "ordering is transitive"
          (and [ x <= z | (x, y) <- pairs, x <= y, z <- nodes, y <= z ])
    check "genvars print first" (all (\x -> compareVMItem (VMGenvar i) x == LT) (loops ++ conds))
    check "same-label loops retain source order"
          (and [ compareVMItem x y == EQ | x <- loops, y <- loops ])
