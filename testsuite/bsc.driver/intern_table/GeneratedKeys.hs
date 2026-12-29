-- GeneratedKeys.hs: a generated name is one entry, whichever way it comes
-- into the table, and it spells itself on every way out.
--
-- The table keeps the names of five families as a number: the typechecker's
-- _tctyvarN, _tcdictN and _tctempN, and the CSE names __iN and __jN.  Such a
-- name comes in as a String (fromString), as UTF-8 bytes (fromUtf8, the way
-- of a name read from a .bo or .ba file), joined from parts (++ and concat)
-- or from its number (fromEnumName).  It goes out as a String (toString), as
-- bytes (utf8Bytes) or read in place.  For each family and numbers of 1 to
-- 17 digits, with each way first in turn, all the ways must give one entry
-- that spells the name.  A spelling one step away from a generated name
-- must stay an entry of its own.  A name made from its number must be found
-- without its String being built: that is what the number is for.  Last,
-- enough names for the table to grow stay entries of their own, which their
-- spellings find again.
import Control.Exception(evaluate)
import Control.Monad(forM_, unless, zipWithM_)
import qualified Data.ByteString.Char8 as BC
import qualified Data.ByteString.Short as SBS
import Data.Int(Int64)
import Data.List(sort)
import Util(stableOrdNub)
import System.Exit(exitFailure)
import System.Mem(getAllocationCounter)

import SpeedyString(InternSnapshot(..), SString, foldrChars, fromEnumName,
                    fromString, fromUtf8, internCount, isSuffixOfChars,
                    lookupChars, snapshotInternState, snapshotProblem,
                    sstringId, toString, utf8Bytes)
import qualified SpeedyString as S

main :: IO ()
main = do
    zipWithM_ (\k (whole, ways) -> same whole (rotate k ways)) [0 ..]
              generated
    zipWithM_ (\k whole -> same whole (rotate k (plainWays whole))) [0 ..]
              nearby
    -- a negative number is spelled out
    forM_ families $ \(name, prefix) ->
      same (prefix ++ "-1")
           [fromEnumName name (-1), fromString (prefix ++ "-1")]
    -- names of two families with one number, and a name and its neighbours
    let spellings = map fst generated ++ nearby
    ids <- mapM (evaluate . sstringId . fromString) spellings
    check "different spellings are different entries"
          (length (stableOrdNub ids) == length (stableOrdNub spellings))
    -- every entry is found by its spelling, and no spelling has two entries
    snap <- snapshotInternState
    forM_ (internEntries snap) $ \(i, s) ->
      check ("entry " ++ show i ++ " is found by its spelling " ++ show s)
            (sstringId (fromString s) == i)
    n <- internCount
    check "finding the entries adds none" (n == internNextId snap)
    check ("no spelling has two entries: " ++ show (snapshotProblem snap))
          (snapshotProblem snap == Nothing)
    -- a CSE name costs what a typechecker name costs to find, not what a
    -- name of an unknown family costs, whose String is built
    known <- perCall "tctyvar"
    cse <- mapM perCall ["_i", "_j"]
    other <- perCall "zz"
    check ("a CSE name is found by its number without its String; bytes " ++
           "allocated per call: " ++ show (known, cse, other))
          (all (\c -> 4 * abs (c - known) < other - known) cse)
    -- more names than the first table holds
    let many = [ (name, prefix, k) | k <- [0 .. 69999 :: Int]
               , (name, prefix) <- drop 3 families ]
        byNumber (name, _, k) = evaluate (sstringId (fromEnumName name k))
        bySpelling (_, prefix, k) =
            evaluate (sstringId (fromString (prefix ++ show k)))
    first <- mapM byNumber many
    check "names made from their numbers stay apart as the table grows"
          (let s = sort first in and (zipWith (<) s (drop 1 s)))
    grown <- internCount
    again <- mapM bySpelling many
    check "their spellings find them again" (again == first)
    still <- internCount
    check "finding them adds no entry" (still == grown)

-- the name that fromEnumName takes, and the prefix that it spells
families :: [(String, String)]
families = [("tctyvar", "_tctyvar"), ("tcdict", "_tcdict"),
            ("tctemp", "_tctemp"), ("_i", "__i"), ("_j", "__j")]

-- 1 to 17 digits.  How many digits are kept as a number depends on the
-- width of Int, but the entry is the same on every way for all of them;
-- 1, 2^28 and 2^29 + 1 would share a key if the key were cut to 32 bits.
numbers :: [Integer]
numbers = [0, 1, 7, 9, 10, 42, 100, 2 ^ (28 :: Int) - 1, 2 ^ (28 :: Int),
           2 ^ (29 :: Int) + 1, 99999999, 100000000, 100000000000000,
           999999999999999, 1000000000000000, 12345678901234567]

generated :: [(String, [SString])]
generated =
    [ (whole, [ fromString whole
              , fromBytes whole
              , fromString prefix S.++ fromString digits
              , S.concat [fromString (take 2 prefix),
                          fromString (drop 2 prefix ++ front),
                          fromString final]
              ] ++
              [ fromEnumName name (fromInteger n) | fits n ] ++
              [ S.concat [fromEnumName name (fromInteger (n `div` 10)),
                          fromString (show (n `mod` 10))]
              | n >= 10, fits n ])
    | (name, prefix) <- families, n <- numbers
    , let digits = show n
          (front, final) = splitAt (length digits - 1) digits
          whole = prefix ++ digits ]
  where fits n = n <= toInteger (maxBound :: Int)

-- one step away from a generated name: no number, a leading zero, a
-- suffix, a sign, one underscore more or less, a letter less, another letter
nearby :: [String]
nearby =
    stableOrdNub (concat [ [prefix, prefix ++ "00", prefix ++ "07", prefix ++ "7x",
                   prefix ++ "-1", prefix ++ "+7", "_" ++ prefix ++ "7",
                   drop 1 prefix ++ "7", take (length prefix - 1) prefix ++ "7"]
                | (_, prefix) <- families ] ++
         ["__k7", "__I7", "__ij7", "__"])

-- as a String, as bytes, and joined at every place
plainWays :: String -> [SString]
plainWays whole = [fromString whole, fromBytes whole] ++
                  [ fromString a S.++ fromString b
                  | k <- [0 .. length whole], let (a, b) = splitAt k whole ]

-- as UTF-8 bytes; every spelling here is ASCII
fromBytes :: String -> SString
fromBytes s = case fromUtf8 (BC.pack s) of
                Just x -> x
                Nothing -> error ("fromUtf8 refuses " ++ show s)

-- The ways, taken in this order, all give one entry, and the entry gives
-- the spelling back as a String, as bytes and read in place.
same :: String -> [SString] -> IO ()
same whole ways = do
    ids <- mapM (evaluate . sstringId) ways
    check ("one entry for " ++ show whole ++ ", not " ++ show ids)
          (and (zipWith (==) ids (drop 1 ids)))
    let s = fromString whole
    check ("the entry spells " ++ show whole ++ ", not " ++ show (toString s))
          (toString s == whole)
    check ("the entry has the bytes of " ++ show whole ++ ", not " ++
           show (utf8Bytes s))
          (utf8Bytes s == Just (SBS.toShort (BC.pack whole)))
    check ("the entry reads in place as " ++ show whole)
          (foldrChars (:) [] s == whole && isSuffixOfChars (drop 1 whole) s &&
           lookupChars [(whole, ())] s == Just ())

rotate :: Int -> [a] -> [a]
rotate k xs = drop m xs ++ take m xs
  where m = if null xs then 0 else k `mod` length xs

-- bytes allocated by one call of fromEnumName for a name that is in the table
perCall :: String -> IO Int64
perCall name = do
    let count = 2000 :: Int
        -- a function, so that the second pass calls fromEnumName again
        find :: Int -> IO ()
        find 0 = return ()
        find n = do _ <- evaluate (sstringId (fromEnumName name n))
                    find (n - 1)
    find count
    before <- getAllocationCounter
    find count
    after <- getAllocationCounter
    return ((before - after) `div` fromIntegral count)

check :: String -> Bool -> IO ()
check what ok = unless ok $ do putStrLn ("FAIL: " ++ what)
                               exitFailure
