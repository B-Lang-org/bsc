-- PackedSpelling.hs: every way of interning a spelling gives one entry.
-- A spelling is interned as a String, joined from interned parts by ++ and
-- by concat, and, for a generated name, made by fromEnumName.  Whichever
-- comes first, the others must find its entry, and the entry must spell
-- the String.  The spellings cover each UTF-8 width and its first and last
-- code points, NUL, surrogates alone and next to each other, generated
-- names of 1 to 17 digits, and spellings one step away from a generated
-- name.
import Control.Exception(evaluate)
import Control.Monad(forM_, unless, zipWithM_)
import System.Exit(exitFailure)

import SpeedyString(InternSnapshot(..), SString, fromEnumName, fromString,
                    internCount, snapshotInternState, snapshotProblem,
                    sstringId, toString)
import qualified SpeedyString as S

main :: IO ()
main = do
    -- plain spellings: as a String first, then from parts; then the reverse
    forM_ plain $ \parts -> do
      one (concat parts ++ "<") [asString, byConcat, byAppend] (parts ++ ["<"])
      one (concat parts ++ ">") [byConcat, asString, byAppend] (parts ++ [">"])
      one (concat parts ++ "=") [byAppend, byConcat, asString] (parts ++ ["="])
    -- generated names and their neighbours, each way first in turn
    zipWithM_ (\k (whole, ways) -> same whole (rotate k ways)) [0 ..] generated
    forM_ nearby $ \parts -> do
      one (concat parts) [byConcat, asString, byAppend] parts
    -- a name with a leading zero is not the generated name
    check "_tctyvar05 is not _tctyvar5"
          (fromString "_tctyvar05" /= fromEnumName "tctyvar" 5 &&
           toString (fromString "_tctyvar0" S.++ fromString "5") == "_tctyvar05")
    -- two surrogates joined stay two code points
    check "joined surrogates are not one code point"
          (fromString "\xD83D" S.++ fromString "\xDE00" /= fromString "\x1F600" &&
           toString (S.concat [fromString "\xD83D", fromString "\xDE00"])
             == "\xD83D\xDE00")
    -- joins of nothing and of one string
    let x = fromString "x"
        v = fromEnumName "tctemp" 3
    check "joins of nothing and of one string"
          (S.concat [] == fromString "" && S.concat [x] == x &&
           S.concat [v] == v && x S.++ fromString "" == x &&
           fromString "" S.++ v == v)
    -- every entry is found by its spelling, and no spelling has two entries
    snap <- snapshotInternState
    forM_ (internEntries snap) $ \(i, s) ->
      check ("entry " ++ show i ++ " is found by its spelling " ++ show s)
            (sstringId (fromString s) == i)
    n <- internCount
    check "finding the entries adds none" (n == internNextId snap)
    check ("no spelling has two entries: " ++ show (snapshotProblem snap))
          (snapshotProblem snap == Nothing)

-- Ways of interning the spelling that the parts make.
asString, byConcat, byAppend :: [String] -> SString
asString = fromString . concat
byConcat = S.concat . map fromString
byAppend = foldr (\p s -> fromString p S.++ s) (fromString "")

-- The ways, taken in this order, all give the entry that spells whole.
one :: String -> [[String] -> SString] -> [String] -> IO ()
one whole ways parts = same whole (map ($ parts) ways)

same :: String -> [SString] -> IO ()
same whole ways = do
    ids <- mapM (evaluate . sstringId) ways
    check ("one entry for " ++ show whole ++ ", not " ++ show ids)
          (and (zipWith (==) ids (drop 1 ids)))
    check ("the entry spells " ++ show whole ++ ", not " ++
           show (map toString ways))
          (all ((== whole) . toString) ways)

rotate :: Int -> [a] -> [a]
rotate k xs = drop m xs ++ take m xs
  where m = if null xs then 0 else k `mod` length xs

-- the first and the last code point of each UTF-8 lead byte range, and the
-- surrogates
chars :: [Char]
chars = "\0\x1\x7F\x80\x7FF\x800\xFFF\x1000\xCFFF\xD000\xD7FF\xD800\xDBFF" ++
        "\xDC00\xDFFF\xE000\xFFFF\x10000\x3FFFF\x40000\xFFFFF\x100000\x10FFFF"

plain :: [[String]]
plain =
    [ [], [""], ["a"], ["a", "b"], ["a", "", "b"], ["ab", "c"], ["a", "bc"] ] ++
    concat [ [ [[c]], ["a", [c]], [[c], "b"], ["a", [c], "b"], [[c], [c]] ]
           | c <- chars ] ++
    [ ["\xD83D", "\xDE00"], ["\x1F600"], ["\xDE00", "\xD83D"],
      ["\x2218", "\x1F600", "\0", "z"] ]

-- 1, 15, 16 and 17 digits: up to 15 digits a generated name is kept as a
-- number, but the entry is the same on every way to it for all of them
numbers :: [Integer]
numbers = [0, 7, 42, 100000000000000, 999999999999999, 1000000000000000,
           12345678901234567]

generated :: [(String, [SString])]
generated =
    [ (whole, [ fromString whole
              , S.concat [fromString ("_" ++ take 3 tag),
                          fromString (drop 3 tag ++ digits)]
              , fromString ("_" ++ tag) S.++ fromString digits
              , S.concat [fromString ("_" ++ tag ++ front),
                          fromString final]
              ] ++
              [ fromEnumName tag (fromInteger n) | fits n ] ++
              [ S.concat [fromEnumName tag (fromInteger (n `div` 10)),
                          fromString (show (n `mod` 10))]
              | n >= 10, fits n ])
    | tag <- ["tctyvar", "tcdict", "tctemp"], n <- numbers
    , let digits = show n
          (front, final) = splitAt (length digits - 1) digits
          whole = "_" ++ tag ++ digits ]
  where fits n = n <= toInteger (maxBound :: Int)

-- one step away from a generated name
nearby :: [[String]]
nearby =
    [ ["_tctyvar", "05"], ["_tctyvar0", "0"], ["_tctyvar", "+5"],
      ["_tctyvar", "5", "x"], ["_tctyvar", "5", "\0"], ["_tctyvar"],
      ["_tctyvars", "5"], ["_tctyva", "5"], ["tctyvar", "5"],
      ["_tctemp", "-1"], ["_tcdict", " 2"], ["_tctyvar", "\x665"],
      ["_tcdict", "1", "\xD800"], ["_TCTYVAR", "5"], ["_tctyvar5", "_tctyvar5"] ]

check :: String -> Bool -> IO ()
check what ok = unless ok $ do putStrLn ("FAIL: " ++ what)
                               exitFailure
