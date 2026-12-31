-- Checks ISyntax.getIExprPosition, the position of an expression, and the
-- two helpers of Position that it scans with (firstPosWith, isNoPosition).
--
-- A position is useful when it is not in a library file. The rule is that
-- of Position.firstPos: the first useful position that is not noPosition,
-- else the first position that is not noPosition, else noPosition.
-- getIExprPosition applies it to the binder and the body of a lambda, to the
-- head and the arguments of an application, and to the stamps of a heap
-- reference, without building that list. Each check prints the position
-- with its library flag, and compares it and firstPos of the list with the
-- rule as it is written out below (rule). Nothing behind the first useful
-- position may be evaluated: in the checks of that, the rest of the
-- expression is a call to error.
module Main (main) where

import qualified Control.Exception as CE
import qualified Data.Set as S
import System.IO

import FStringCompat (mkFString)
import ISyntax
import Id (mkId)
import Position
import PreStrings (fsEmpty)

src1, src2, lib1, lib2, stampLib, stampSrc, noPosLib :: Position
src1 = mkPositionFull (mkFString "Design.bsv") 3 5 False
src2 = mkPositionFull (mkFString "Design.bsv") 7 1 False
lib1 = mkPositionFull (mkFString "Prelude.bs") 10 2 True
lib2 = mkPositionFull (mkFString "Prelude.bs") 20 4 True
-- two stamps of one file, the library one first in the order of a set
stampLib = mkPositionFull (mkFString "Stamps.bsv") 1 1 True
stampSrc = mkPositionFull (mkFString "Stamps.bsv") 2 1 False
-- equal to noPosition, since equality does not compare the library flag
noPosLib = mkPositionFull fsEmpty (-1) (-1) True

-- the part of an expression that must not be evaluated
notEvaluated :: a
notEvaluated = error "evaluated past the first useful position"

type Expr = IExpr ()

-- a variable at a position
var :: Position -> Expr
var p = IVar (mkId p (mkFString "x"))

-- a lambda and a type lambda whose binder is at a position
lam, tlam :: Position -> Expr -> Expr
lam p e = ILam (mkId p (mkFString "v")) (ITNum 0) e
tlam p e = ILAM (mkId p (mkFString "t")) IKNum e

app :: Expr -> [Expr] -> Expr
app f es = IAps f [] es

-- a heap reference with these stamps
ref :: [Position] -> Expr
ref ps = IRefT (ITNum 0) 0 (S.fromList ps) ()

-- The rule, written on the fields of a position. Equality of positions
-- does not compare the library flag, so nothing here uses it.
rule :: [Position] -> Position
rule = go Nothing
  where
    go fallback [] = maybe noPosition id fallback
    go fallback (p : ps)
      | isEmpty p = go fallback ps
      | not (pos_is_stdlib p) = p
      | otherwise = go (maybe (Just p) Just fallback) ps
    isEmpty p = pos_file p == fsEmpty && pos_line p == -1 && pos_column p == -1

-- A check: its name, the list that the rule is applied to, and the position
-- under test.
type Check = (String, [Position], Position)

-- firstPosWith f p xs, with a function that is not the identity
scan :: String -> Position -> [(Int, Position)] -> Check
scan name p xs = (name, p : map snd xs, firstPosWith snd p xs)

expr :: String -> [Position] -> Expr -> Check
expr name ps e = (name, ps, getIExprPosition e)

checks :: [Check]
checks =
  [ scan "scan: useful start, rest not evaluated" src1 notEvaluated
  , scan "scan: empty start, useful element, rest not evaluated"
      noPosition ((1, src2) : notEvaluated)
  , scan "scan: library start, library, useful, rest not evaluated"
      lib1 ((1, lib2) : (2, src1) : notEvaluated)
  , scan "scan: library start, later library element" lib2 [(1, lib1)]
  , scan "scan: library start, elements without position"
      lib1 [(1, noPosition), (2, noPosLib)]
  , scan "scan: empty start, library, empty, useful"
      noPosition [(1, lib2), (2, noPosition), (3, src2)]
  , scan "scan: flagged empty start, no elements" noPosLib []
  , scan "scan: empty start, flagged empty element" noPosition [(1, noPosLib)]

  , expr "lambda: useful binder, body not evaluated"
      [src1, notEvaluated] (lam src1 notEvaluated)
  , expr "lambda: library binder, useful body" [lib1, src2] (lam lib1 (var src2))
  , expr "lambda: library binder, library body" [lib1, lib2] (lam lib1 (var lib2))
  , expr "lambda: library binder, body without position"
      [lib1, noPosition] (lam lib1 (var noPosition))
  , expr "lambda: library binder, flagged empty body"
      [lib1, noPosLib] (lam lib1 (var noPosLib))
  , expr "lambda: binder without position, useful body"
      [noPosition, src1] (lam noPosition (var src1))
  , expr "lambda: binder without position, library body"
      [noPosition, lib2] (lam noPosition (var lib2))
  , expr "lambda: binder without position, body without position"
      [noPosition, noPosition] (lam noPosition (var noPosition))
  , expr "lambda: binder without position, flagged empty body"
      [noPosition, noPosLib] (lam noPosition (var noPosLib))
  , expr "lambda: flagged empty binder, useful body"
      [noPosLib, src2] (lam noPosLib (var src2))
  , expr "lambda: flagged empty binder, body without position"
      [noPosLib, noPosition] (lam noPosLib (var noPosition))
  , expr "lambda in a lambda: library binders, useful body"
      [lib1, lib2, src1] (lam lib1 (lam lib2 (var src1)))
  , expr "type lambda: useful binder, body not evaluated"
      [src2, notEvaluated] (tlam src2 notEvaluated)
  , expr "type lambda: library binder, useful body"
      [lib2, src1] (tlam lib2 (var src1))
  , expr "type lambda: binder without position, library body"
      [noPosition, lib1] (tlam noPosition (var lib1))
  , expr "type lambda: binder without position, flagged empty body"
      [noPosition, noPosLib] (tlam noPosition (var noPosLib))

  , expr "application: useful head, arguments not evaluated"
      (src1 : notEvaluated) (app (var src1) notEvaluated)
  , expr "application: head without position, useful argument, rest not evaluated"
      (noPosition : src2 : notEvaluated)
      (app (var noPosition) (var src2 : notEvaluated))
  , expr "application: library head, library, useful, rest not evaluated"
      (lib1 : lib2 : src1 : notEvaluated)
      (app (var lib1) (var lib2 : var src1 : notEvaluated))
  , expr "application: library head, library argument, argument without position"
      [lib2, lib1, noPosition] (app (var lib2) [var lib1, var noPosition])
  , expr "application: head without position, library, empty, library"
      [noPosition, lib1, noPosition, lib2]
      (app (var noPosition) [var lib1, var noPosition, var lib2])
  , expr "application: head and arguments without position"
      [noPosition, noPosition, noPosLib]
      (app (var noPosition) [var noPosition, var noPosLib])
  , expr "application: flagged empty head, no arguments" [noPosLib] (app (var noPosLib) [])
  , expr "application: the head is a lambda with a library binder"
      [lib1, noPosition, src2] (app (lam lib1 (var noPosition)) [var src2])

  , expr "heap reference: no stamp" [] (ref [])
  , expr "heap reference: one useful stamp" [src1] (ref [src1])
  , expr "heap reference: one library stamp" [lib1] (ref [lib1])
  , expr "heap reference: one flagged empty stamp" [noPosLib] (ref [noPosLib])
  , expr "heap reference: two useful stamps" [src1, src2] (ref [src2, src1])
  , expr "heap reference: two library stamps" [lib1, lib2] (ref [lib2, lib1])
  , expr "heap reference: library stamp, then useful stamp"
      [stampLib, stampSrc] (ref [stampLib, stampSrc])
  ]

main :: IO ()
main = do
  hSetBuffering stdout LineBuffering
  mapM_ noPos
    [ ("noPosition", noPosition), ("noPosition with the library flag", noPosLib)
    , ("the command line", cmdPosition), ("a useful position", src1)
    , ("a library position", lib1) ]
  mapM_ check checks
  where noPos (name, p) = putStrLn ("isNoPosition, " ++ name ++ ": " ++ show (isNoPosition p))

check :: Check -> IO ()
check (name, ps, p) = do
  r <- tryPos p
  l <- tryPos (firstPos ps)
  want <- tryPos (rule ps)
  putStrLn (name ++ ": " ++ r ++
            (if r == want then "" else ", but the rule gives: " ++ want) ++
            (if l == want then "" else ", and firstPos of the list: " ++ l))

-- the position as bsc prints it and whether it has the library flag, or
-- FAILED when evaluating it runs into notEvaluated
tryPos :: Position -> IO String
tryPos p = do
  r <- CE.try (CE.evaluate p) :: IO (Either CE.ErrorCall Position)
  return (either failed showPos r)
  where failed (CE.ErrorCall msg) = "FAILED, " ++ msg
        showPos q = prPosition q ++ (if pos_is_stdlib q then " (library)" else "")
