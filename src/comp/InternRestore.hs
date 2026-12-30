-- Reading the intern table that bsc -trace-intern-table writes, and
-- restoring it in a program run against the bsc library (util/bluehs):
--
-- > main = withRestoredInterns "Top.intern.json" $ do
-- >     ... -- decode the .ba, run passes: SStrings compare as they did in bsc
--
-- SString's Ord compares interning ids, not spellings, so a program that
-- decodes a compile's .bo or .ba files and runs passes over them orders
-- names as that compile did only if it restores the compile's table first.
module InternRestore(
    readInternTable, decodeInternTable,
    restoreInternTable, withRestoredInterns
  ) where

import Control.Exception(IOException, try)
import Data.Char(chr)
import Data.Word(Word8)
import System.IO.Error(ioeGetErrorString)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as BC
import qualified Data.ByteString.Lazy as BL

import SpeedyString(InternSnapshot(..), snapshotProblem, restoreInternState,
                    renderInternTable)

-- The snapshot a table holds, if it is valid (SpeedyString.validSnapshot)
-- and the bytes are exactly those renderInternTable writes for it (and so
-- for no other snapshot).
decodeInternTable :: BL.ByteString -> Either String InternSnapshot
decodeInternTable table = do
    snap <- parseTable bytes
    maybe (Right ()) Left (snapshotProblem snap)
    asWritten bytes snap
  where
    bytes = BL.toStrict table

-- The snapshot, if the bytes are exactly those renderInternTable writes for
-- it.
asWritten :: BS.ByteString -> InternSnapshot -> Either String InternSnapshot
asWritten bytes snap = do
    canonical <- renderInternTable snap
    case firstDifference (BL.toChunks canonical) bytes of
      Nothing -> Right snap
      Just k -> Left (place bytes k <> " differs from the table's form as " <>
                      "-trace-intern-table writes it")

-- Where a byte is: its line, from 1, and its offset, from 0.
place :: BS.ByteString -> Int -> String
place bytes k = "line " <> show (1 + BC.count '\n' (BS.take k bytes)) <>
                " (byte " <> show k <> ")"

-- The offset at which the bytes stop being the chunks in sequence, if they
-- do.  A chunk is dropped once it is compared, so the table is never held
-- twice.
firstDifference :: [BS.ByteString] -> BS.ByteString -> Maybe Int
firstDifference = go 0
  where
    go !k [] rest | BS.null rest = Nothing
                  | otherwise = Just k
    go !k (c : cs) rest
      | c `BS.isPrefixOf` rest = go (k + n) cs (BS.drop n rest)
      | otherwise = Just (k + common 0)
      where
        n = BS.length c
        m = min n (BS.length rest)
        common i | i < m && BS.index c i == BS.index rest i = common (i + 1)
                 | otherwise = i

-- A table in the shape renderInternTable gives it: the two keys in order,
-- then one [id, spelling] entry per line, in ASCII.  A number may be padded
-- with zeros and any character may be a \u escape here; the comparison in
-- decodeInternTable holds both to the one form renderInternTable writes.
-- A \u escape of a surrogate is that Char, as renderInternTable writes it,
-- unless it is a high one followed by the escape of a low one: those are
-- one character, as they are in JSON text.
parseTable :: BS.ByteString -> Either String InternSnapshot
parseTable bytes = do
    p1 <- text "{\"internNextId\":" 0
    (n, p2) <- number p1
    p3 <- text ",\"internEntries\":[" p2
    (es, p4) <- if next `BS.isPrefixOf` BS.drop p3 bytes
                  then entry (p3 + 2) []
                  else Right ([], p3)
    p5 <- text "\n]}\n" p4
    if p5 == len then Right (InternSnapshot n es)
                 else problem p5 "text after the table"
  where
    len = BS.length bytes
    -- what opens an entry
    next = BC.pack "\n["

    -- the byte at an offset, or past the end 0, which no table holds
    byte :: Int -> Word8
    byte p = if p < len then BS.index bytes p else 0

    problem :: Int -> String -> Either String a
    problem p what = Left (place bytes p <> ": " <> what)

    text :: String -> Int -> Either String Int
    text s p
      | BC.pack s `BS.isPrefixOf` BS.drop p bytes = Right (p + length s)
      | otherwise = problem p ("expected " <> show s)

    -- an entry after its opening bracket, then the entries that follow it
    entry :: Int -> [(Int, String)] -> Either String ([(Int, String)], Int)
    entry p acc = do
        (i, p1) <- number p
        p2 <- text ",\"" p1
        (s, p3) <- spelling p2 []
        p4 <- text "]" p3
        let acc' = (i, s) : acc
        if byte p4 == 0x2C && next `BS.isPrefixOf` BS.drop (p4 + 1) bytes
          then entry (p4 + 3) acc'
          else Right (reverse acc', p4)

    -- decimal digits, as a number that fits an Int
    number :: Int -> Either String (Int, Int)
    number p = go p 0
      where
        go q !n
          | w >= 0x30 && w <= 0x39 =
              let d = fromIntegral (w - 0x30)
              in  if n > (maxBound - d) `div` 10
                    then problem p "a number too large to be an id"
                    else go (q + 1) (n * 10 + d)
          | q == p = problem p "expected a number in decimal digits"
          | otherwise = Right (n, q)
          where w = byte q

    -- a spelling after its opening quote, through its closing one
    spelling :: Int -> String -> Either String (String, Int)
    spelling p acc
      | p >= len = problem p "the table ends inside a spelling"
      | w == 0x22 = let !s = reverse acc in Right (s, p + 1)
      | w == 0x5C = escape (p + 1) acc
      | w >= 0x20 && w < 0x7F = let !c = chr (fromIntegral w)
                                in  spelling (p + 1) (c : acc)
      | otherwise = problem p ("byte " <> show w <> " in a spelling, where " <>
                               "-trace-intern-table writes an escape")
      where w = BS.index bytes p

    -- the escapes renderInternTable writes, after the backslash
    escape :: Int -> String -> Either String (String, Int)
    escape p acc =
        case byte p of
          0x22 -> spelling (p + 1) ('"' : acc)
          0x5C -> spelling (p + 1) ('\\' : acc)
          0x6E -> spelling (p + 1) ('\n' : acc)
          0x72 -> spelling (p + 1) ('\r' : acc)
          0x74 -> spelling (p + 1) ('\t' : acc)
          0x75 | Just u <- hex4 (p + 1) -> unit u (p + 5) acc
          _ -> problem (p - 1) "an escape that -trace-intern-table does not write"

    -- a \u escape's value, with the bytes after it
    unit :: Int -> Int -> String -> Either String (String, Int)
    unit u p acc
      | u >= 0xD800 && u < 0xDC00, byte p == 0x5C, byte (p + 1) == 0x75,
        Just l <- hex4 (p + 2), l >= 0xDC00 && l < 0xE000 =
          let !c = chr (0x10000 + (u - 0xD800) * 0x400 + (l - 0xDC00))
          in  spelling (p + 6) (c : acc)
      | otherwise = let !c = chr u in spelling p (c : acc)

    -- four hexadecimal digits in lower case
    hex4 :: Int -> Maybe Int
    hex4 p = go (0 :: Int) 0
      where
        go 4 v = Just v
        go k v
          | w >= 0x30 && w <= 0x39 = go (k + 1) (v * 16 + fromIntegral w - 0x30)
          | w >= 0x61 && w <= 0x66 = go (k + 1) (v * 16 + fromIntegral w - 0x57)
          | otherwise = Nothing
          where w = byte (p + k)

-- decodeInternTable of a file; a file that cannot be read is a Left that
-- says why, without the path.
readInternTable :: FilePath -> IO (Either String InternSnapshot)
readInternTable path =
    fmap (>>= decodeInternTable . BL.fromStrict) (tableBytes path)

tableBytes :: FilePath -> IO (Either String BS.ByteString)
tableBytes path = do
    r <- try (BS.readFile path)
    return $ case r of
      Left e -> Left ("cannot read the file: " <>
                      ioeGetErrorString (e :: IOException))
      Right bytes -> Right bytes

-- Read a table and restore it (SpeedyString.restoreInternState), which must
-- come before anything in the process is interned.  restoreInternState
-- checks the snapshot itself (snapshotProblem), so only the table's form is
-- checked here, and the snapshot is checked once.
restoreInternTable :: FilePath -> IO (Either String ())
restoreInternTable path = do
    r <- tableBytes path
    either (return . Left) restoreInternState
           (r >>= \bytes -> parseTable bytes >>= asWritten bytes)

-- Restore the table at the path, then run the action; a table that cannot
-- be read or restored is an IOError naming the path, and the action does
-- not run.  Call it first in main.  The table is the process's and stays
-- restored when the action ends; restoreInternState refuses a restore once
-- any string is interned, so another table takes a new process.
withRestoredInterns :: FilePath -> IO a -> IO a
withRestoredInterns path act = do
    r <- restoreInternTable path
    case r of
      Left problem -> ioError (userError (path <> ": " <> problem))
      Right () -> act
