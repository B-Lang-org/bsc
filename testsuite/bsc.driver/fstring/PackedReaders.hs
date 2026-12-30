-- PackedReaders.hs: the readers of a stored spelling answer as the String
-- does.  Each reader of FStringCompat is compared with the List function on
-- getFString, over spellings of each UTF-8 width and its first and last
-- code points, NUL, surrogates, generated names and their neighbours, and
-- over keys that are those spellings, their suffixes and near misses.
-- The readers intern nothing.
import Control.Exception(evaluate)
import Control.Monad(forM_, unless)
import Data.Char(isAlpha, isDigit)
import Data.List(isSuffixOf, tails)
import Data.Maybe(listToMaybe)
import System.Exit(exitFailure)

import FStringCompat
import SpeedyString(internCount)

main :: IO ()
main = do
    -- the subjects are interned before the readers are asked
    forM_ subjects $ \(_, fs) -> evaluate (fs == fs)
    n0 <- internCount
    forM_ subjects $ \(what, fs) -> do
      let s = getFString fs
      check (what ++ ": foldrFString (:) []") (foldrFString (:) [] fs == s)
      check (what ++ ": foldrFString stops when the function does")
            (foldrFString (\c _ -> [c]) [] fs == take 1 s)
      check (what ++ ": headFString") (headFString fs == listToMaybe s)
      forM_ [-1, 0, 1, 2, 3, length s - 1, length s, length s + 1] $ \n ->
        check (what ++ ": takeFString " ++ show n) (takeFString n fs == take n s)
      forM_ tests $ \(name, p) ->
        check (what ++ ": allFString " ++ name) (allFString p fs == all p s)
      forM_ (keys ++ tails s ++ map ('x' :) (tails s)) $ \k -> do
        check (what ++ ": eqFString " ++ show k) (eqFString fs k == (s == k))
        check (what ++ ": isSuffixOfFString " ++ show k)
              (isSuffixOfFString k fs == isSuffixOf k s)
      forM_ tables $ \(name, tbl) ->
        check (what ++ ": lookupFString in " ++ name)
              (lookupFString tbl fs == lookup s tbl)
    n1 <- internCount
    check "the readers intern nothing" (n1 == n0)
    -- a long suffix of a long spelling, and one that is too long by one
    let long = replicate 300000 'a' ++ "\xE9" ++ replicate 300000 'b'
        fs = mkFString long
    _ <- evaluate (fs == fs)
    n2 <- internCount
    check "long: a long suffix" (isSuffixOfFString (drop 7 long) fs)
    check "long: the whole spelling" (isSuffixOfFString long fs)
    check "long: one more than the spelling" (not (isSuffixOfFString ('a' : long) fs))
    check "long: a suffix that differs at its start"
          (not (isSuffixOfFString ('b' : drop 8 long) fs))
    check "long: eqFString" (eqFString fs long && not (eqFString fs (drop 1 long)))
    check "long: takeFString" (takeFString 3 fs == "aaa")
    n3 <- internCount
    check "long: the readers intern nothing" (n3 == n2)
    putStrLn "packed readers: ok"

-- The subjects: each spelling interned as a String, and the generated names.
subjects :: [(String, FString)]
subjects =
    [ (show s, mkFString s) | s <- spellings ] ++
    [ ("generated " ++ tag ++ " " ++ show n, enumFString tag n)
    | tag <- ["tctyvar", "tcdict", "tctemp"], n <- [0, 5, 10, 123456789] ]

spellings :: [String]
spellings =
    [ "", "a", "ab", "abc", "->", "-", "-x", ">", "$", "$display", "$d"
    , "0", "9", "12345", "12a", "a12", "\x661"
    , "_AlwaysEnabled", "x_AlwaysEnabled", "_AlwaysEnable", "AlwaysEnabled"
    , "x_AlwaysEnabledx", "_AlwaysEnabled_AlwaysEnabled"
    , "\0", "a\0", "\0a", "a\0b"
    , "\x7F", "\x80", "\x7FF", "\x800", "\xFFFF", "\x10000", "\x10FFFF"
    , "caf\xE9", "\xE9", "x\x3BBy", "\x20AC", "\x1F600", "ab\x1F600", "\x1F600z"
    , "\xD800", "\xDFFF", "a\xD83D", "\xD83D\xDE00", "\xDE00\xD83D"
    , "_tctyvar", "_tctyvar5", "_tctyvar05", "_tctyvar5x", "_tcdict10"
    , "_tctemp123456789", "tctyvar5" ]

-- Keys asked of every subject, beside its own suffixes.
keys :: [String]
keys = spellings ++
       [ "b", "c", "bc", "xab", "x", "5", "05", "r5", "_tctyvar50", "1"
       , "\xA9", "\xC9", "\x3BB", "\x3BBy", "\xAC", "\x80\x80", "\xDE00"
       , "\x600", "\x1F601", "y", "\0\0" ]

tests :: [(String, Char -> Bool)]
tests = [ ("isDigit", isDigit), ("isAlpha", isAlpha), ("(== 'a')", (== 'a'))
        , ("(/= '\\0')", (/= '\0')), ("(< '\\x800')", (< '\x800'))
        , ("const True", const True), ("const False", const False) ]

-- Tables with repeated keys (the first one answers) and without the key.
tables :: [(String, [(String, Int)])]
tables = [ ("an empty table", [])
         , ("the keys", zip keys [0 ..])
         , ("the keys backwards, twice", zip (reverse keys ++ reverse keys) [0 ..])
         , ("keys of one Char", [ ([c], fromEnum c) | c <- "a-0$_\0\xE9\x1F600" ]) ]

check :: String -> Bool -> IO ()
check what ok = unless ok $ do putStrLn ("FAIL: " ++ what)
                               exitFailure
