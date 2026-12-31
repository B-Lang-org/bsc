module Main_ccsyntaxtest(main) where

import System.Exit(exitFailure)

import CCSyntax
import PPrint(ppString)

-- The constructors cAnd and cOr simplify an expression with a Boolean literal.

assertEq :: String -> String -> String -> IO ()
assertEq name actual expected =
    if actual == expected
    then putStrLn ("PASS: " ++ name)
    else do
      putStrLn ("FAIL: " ++ name)
      putStrLn ("  expected: " ++ expected)
      putStrLn ("  actual:   " ++ actual)
      exitFailure

main :: IO ()
main = do
    let a = var "a"
        b = var "b"
        f = mkBool False
        t = mkBool True
        text e = ppString (stmt e)
    assertEq "false || b is b"          (text (cOr f b)) (text b)
    assertEq "b || false is b"          (text (cOr b f)) (text b)
    assertEq "false || false is false"  (text (cOr f f)) (text f)
    assertEq "(false && a) || b is b"   (text (cOr (cAnd f a) b)) (text b)
    assertEq "b || (a && false) is b"   (text (cOr b (cAnd a f))) (text b)
    assertEq "true || b is true"        (text (cOr t b)) (text t)
    assertEq "true && b is b"           (text (cAnd t b)) (text b)
    assertEq "false && b is false"      (text (cAnd f b)) (text f)
    assertEq "(true || a) && b is b"    (text (cAnd (cOr t a) b)) (text b)

    putStrLn "ALL CCSYNTAX TESTS PASSED"
