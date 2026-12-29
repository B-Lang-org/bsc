module Main_verilogordtest(main) where

import System.Exit(exitFailure)

import Verilog

assertEq :: (Eq a, Show a) => String -> a -> a -> IO ()
assertEq name actual expected =
    if actual == expected
    then putStrLn ("PASS: " ++ name)
    else do
      putStrLn ("FAIL: " ++ name)
      putStrLn ("  expected: " ++ show expected)
      putStrLn ("  actual:   " ++ show actual)
      exitFailure

-- One item of each kind that Ord VMItem tells apart, in ascending order.
items :: [(String, VMItem)]
items =
    [ ("VMDecl",     VMDecl (VVDecl VDWire Nothing [VVar (mkVId "a")]))
    , ("VMInst",     VMInst { vi_module_name = mkVId "m",
                              vi_inst_name = mkVId "i",
                              vi_inst_params = Right [],
                              vi_inst_ports = [] })
    , ("VMAssign",   VMAssign (VLId (mkVId "a")) (VEConst 0))
    , ("VMStmt",     VMStmt False (VSeq []))
    , ("VMFunction", VMFunction (VFunction (mkVId "f") Nothing [] (VSeq [])))
    , ("VMGroup",    VMGroup False [])
    ]

-- An item as it is, and inside each wrapper that the comparison looks through.
wrapped :: VMItem -> [VMItem]
wrapped x = [ x, VMComment ["c"] x, VMRegGroup (mkVId "r") "s" ["c"] x ]

main :: IO ()
main = do
    -- Two items compare as their positions in the list do, in every
    -- combination of wrappers.
    sequence_ [ assertEq ("compare " ++ nx ++ " " ++ ny)
                         [ compare x' y' | x' <- wrapped x, y' <- wrapped y ]
                         (replicate 9 (compare i j))
              | (i, (nx, x)) <- zip [(0 :: Int) ..] items,
                (j, (ny, y)) <- zip [(0 :: Int) ..] items ]

    putStrLn "ALL VERILOG ORD TESTS PASSED"
