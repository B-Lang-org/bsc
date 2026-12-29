-- StringTable.hs: spellings written to a container and read back.
-- A list of FStrings is written with encodeIO and read with decode and
-- with decodeStrict.  A spelling without a surrogate comes back as the
-- entry that was written, and the container holds its UTF-8 bytes.  A
-- surrogate comes back as U+FFFD, which is how Data.Text encodes it.
-- A name that this process has not interned is interned by the reader,
-- once, and the new names get their ids in the order of the table, also
-- when the last one is used first.  A name whose bytes are not well-formed
-- UTF-8 is refused.
import Control.Exception(SomeException, evaluate, try)
import Control.Monad(forM_, unless)
import Data.Bits((.&.), (.|.), shiftR)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Lazy as BL
import Data.Char(ord)
import Data.List(foldl')
import Data.Word(Word8)
import System.Exit(exitFailure)

import BinData(decode, decodeStrict, encodeIO)
import FStringCompat
import SpeedyString(internCount)

main :: IO ()
main = do
    let fss = map mkFString spellings ++
              [ enumFString tag n | tag <- ["tctyvar", "tcdict", "tctemp"]
                                  , n <- [0, 7, 10, 123456789] ]
        -- each spelling twice: the second use is a reference to the first
        value = fss ++ reverse fss
        expect = map (map replaced . getFString) value
    bytes <- fmap BL.toStrict (encodeIO value)
    let readers = [("decode", decode), ("decodeStrict", decodeStrict)]
                  :: [(String, BS.ByteString -> [FString])]
        -- each reader twice: used from the first spelling on, and from
        -- the last one back
        orders = [("", id), (", last first", reverse)]
                 :: [(String, [Case] -> [Case])]
    forM_ readers $ \(reader, rd) -> forM_ orders $ \(dir, order) -> do
      let how = reader ++ dir
          got = rd bytes
      check (how ++ ": as many spellings as were written")
            (length got == length value)
      forM_ (order (zip3 value expect got)) $ \(fs, s, fs') -> do
        check (how ++ ": " ++ shown s ++ " comes back")
              (getFString fs' == s)
        unless (any surrogate (getFString fs)) $
          check (how ++ ": " ++ shown s ++ " is the entry that was written")
                (fs' == fs)
    forM_ spellings $ \s -> unless (any surrogate s) $
      check ("the container holds the UTF-8 bytes of " ++ shown s)
            (utf8 s `BS.isInfixOf` bytes)
    -- names not interned before: a container is written with three names,
    -- and its bytes are changed to three names that are new here
    let rds = [ ("decode", decode, "bbbb")
              , ("decodeStrict", decodeStrict, "cccc") ]
              :: [(String, BS.ByteString -> [FString], String)]
    forM_ rds $ \(how, rd, end) -> do
      let written = [ "string table name " ++ show k ++ " aaaa"
                    | k <- [1 .. 3 :: Int] ]
          unseen = [ take (length s - 4) s ++ end | s <- written ]
          swap b (s, u) = replaceBytes (utf8 s) (utf8 u) b
      bytes0 <- fmap BL.toStrict (encodeIO (map mkFString written))
      check (how ++ ": the container holds the names written")
            (all ((`BS.isInfixOf` bytes0) . utf8) written)
      n0 <- internCount
      got <- evaluate (rd (foldl' swap bytes0 (zip written unseen)))
      forM_ (reverse got) $ \fs -> evaluate (fs == fs)
      n1 <- internCount
      check (how ++ ": the new names come back") (map getFString got == unseen)
      check (how ++ ": each new name is interned once") (n1 == n0 + 3)
      check (how ++ ": the new names get their ids in the order of the table")
            (and (zipWith (<) got (drop 1 got)))
    -- a name whose bytes are not well-formed UTF-8 is refused: an overlong
    -- form, a surrogate, a sequence cut short
    let name = "string table name dddd"
        illFormed = [ [0x61, 0xC0, 0x80, 0x61], [0xED, 0xA0, 0x80, 0x61]
                    , [0x61, 0x61, 0xE2, 0x82] ] :: [[Word8]]
    bytes1 <- fmap BL.toStrict (encodeIO [mkFString name])
    check "the container holds the name written" (utf8 name `BS.isInfixOf` bytes1)
    forM_ readers $ \(reader, rd) -> forM_ illFormed $ \end -> do
      let bad = BS.pack (encode (take (length name - 4) name) ++ end)
      refused <- raises $
        forM_ (rd (replaceBytes (utf8 name) bad bytes1)) $ \fs ->
          evaluate (length (getFString fs))
      check (reader ++ ": a name ending in the bytes " ++ show end ++
             " is refused") refused
    putStrLn "string table: ok"

spellings :: [String]
spellings =
    [ "", "a", "ab", "_x1", "\0", "a\0b", "a b\n\"c\""
    , "\x7F", "\x80", "\x7FF", "\x800", "\xFFFF", "\x10000", "\x10FFFF"
    , "\xD7FF", "\xE000", "\xFFFD", "caf\xE9", "x\x3BBy", "\x20AC", "ab\x1F600z"
    , "\xD800", "\xDFFF", "a\xD83D", "\xD83D\xDE00", "\xD83Dz", "\xECFF\xD800"
    , "_tctyvar", "_tctyvar5", "_tctyvar05", "_tcdict10x", "tctemp7"
    -- a length is written in base 254: one digit up to 253 bytes
    , replicate 253 'a', replicate 254 'a', replicate 255 'a'
    , replicate 252 'a' ++ "\xE9", replicate 253 'a' ++ "\xE9"
    , replicate 70000 'a' ++ "\xE9" ]

-- What was written, the String expected back, and what was read.
type Case = (FString, String, FString)

-- A spelling for a message, cut if it is long.
shown :: String -> String
shown s = if length s > 40 then show (take 40 s) ++ "..." else show s

-- The bytes with their first old replaced by new.
replaceBytes :: BS.ByteString -> BS.ByteString -> BS.ByteString -> BS.ByteString
replaceBytes old new b = BS.concat [pre, new, BS.drop (BS.length old) rest]
  where (pre, rest) = BS.breakSubstring old b

-- Whether the action ends in an exception.
raises :: IO a -> IO Bool
raises act = fmap (either isException (const False)) (try act)
  where isException :: SomeException -> Bool
        isException _ = True

utf8 :: String -> BS.ByteString
utf8 = BS.pack . encode

surrogate :: Char -> Bool
surrogate c = c >= '\xD800' && c <= '\xDFFF'

replaced :: Char -> Char
replaced c = if surrogate c then '\xFFFD' else c

-- UTF-8 of a String without surrogates.
encode :: String -> [Word8]
encode = concatMap (enc . ord)
  where
    enc n | n < 0x80 = [byte n]
          | n < 0x800 = [byte (0xC0 .|. shiftR n 6), cont n]
          | n < 0x10000 = [byte (0xE0 .|. shiftR n 12), cont (shiftR n 6), cont n]
          | otherwise = [byte (0xF0 .|. shiftR n 18), cont (shiftR n 12),
                         cont (shiftR n 6), cont n]
    cont n = byte (0x80 .|. (n .&. 0x3F))
    byte = fromIntegral :: Int -> Word8

check :: String -> Bool -> IO ()
check what ok = unless ok $ do putStrLn ("FAIL: " ++ what)
                               exitFailure
