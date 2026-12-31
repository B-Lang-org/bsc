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
        lhs = [VLId i, VLSub (VLId i) lo, VLIndexedPartSelect (VLId i) hi lo,
               VLConcat [VLId i, VLId label]]
        -- one item of each kind, in the order in which they are printed
        kinds = [ VMGenvar i,
                  VMDecl (VVDecl VDWire Nothing [VVar i]),
                  VMInst { vi_module_name = i, vi_inst_name = i,
                           vi_inst_params = Right [], vi_inst_ports = [] },
                  VMAssign (VLId i) lo,
                  VMStmt False (VSeq []),
                  VMGenerateFor i lo hi label [],
                  VMGenerateIf lo label [] Nothing [],
                  VMFunction (VFunction i Nothing [] (VSeq [])),
                  VMGroup False [] ]
        -- an item as it is, and in each wrapper that the printing order ignores
        wrapped x = [ x, VMComment ["c"] x, VMRegGroup i "s" ["c"] x ]
        nodes = loops ++ conds ++ [VMGenvar i] ++ [VMAssign x lo | x <- lhs]
        pairs = [(x, y) | x <- nodes, y <- nodes]
    check "generate payloads participate in equality"
          (and [ (compare x y == EQ) == (x == y) | (x, y) <- pairs ])
    check "ordering is transitive"
          (and [ x <= z | (x, y) <- pairs, x <= y, z <- nodes, y <= z ])
    check "assignment targets of different kinds are not equal"
          (and [ (compare x y == EQ) == (x == y) && compare x y == invert (compare y x)
               | x <- lhs, y <- lhs ])
    check "each pair of kinds has one printing order, also in a wrapper"
          (and [ compareVMItem x' y' == compare m n
               | (m, x) <- zip [(0 :: Int) ..] kinds, (n, y) <- zip [0 ..] kinds,
                 x' <- wrapped x, y' <- wrapped y ])
    check "genvars print first" (all (\x -> compareVMItem (VMGenvar i) x == LT) (loops ++ conds))
    check "same-label loops retain source order"
          (and [ compareVMItem x y == EQ | x <- loops, y <- loops ])
  where
    invert LT = GT
    invert EQ = EQ
    invert GT = LT
