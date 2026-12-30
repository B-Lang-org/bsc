-- Utf8Bytes.hs: a spelling's UTF-8 bytes, and interning from UTF-8 bytes.
-- fstringUtf8 gives the UTF-8 encoding of a spelling without a surrogate
-- and nothing for one with a surrogate.  mkFStringUtf8 gives the entry of
-- the String that well-formed bytes decode to, the entry that mkFString of
-- that String finds, and nothing for ill-formed bytes.  Both are compared
-- with an encoder, a decoder and a well-formedness test written here from
-- the Unicode Standard's table of well-formed byte sequences.
import Control.Exception(evaluate)
import Control.Monad(forM_, unless)
import Data.Bits((.&.), (.|.), shiftL, shiftR)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Short as SBS
import Data.Char(chr, ord)
import Data.Word(Word8)
import System.Exit(exitFailure)

import FStringCompat
import SpeedyString(internCount)

main :: IO ()
main = do
    -- spellings to bytes
    forM_ spellings $ \s -> do
      let got = fstringUtf8 (mkFString s)
      if any surrogate s
        then check (show s ++ ": a spelling with a surrogate has no UTF-8 bytes")
                   (got == Nothing)
        else check (show s ++ ": fstringUtf8 is the UTF-8 encoding")
                   (got == Just (SBS.pack (encode s)))
    forM_ generated $ \(tag, n) ->
      check ("generated " ++ tag ++ " " ++ show n ++ ": fstringUtf8")
            (fstringUtf8 (enumFString tag n) ==
               Just (SBS.pack (encode ("_" ++ tag ++ show n))))
    -- bytes to spellings: every sequence of one and of two bytes, and
    -- longer ones around each boundary of the table
    forM_ (short ++ longer ++ joined) $ \b -> do
      let what = "bytes " ++ show b
          bs = BS.pack b
      case (mkFStringUtf8 bs, decode b) of
        (Nothing, Nothing) -> return ()
        (Just _, Nothing) -> check (what ++ ": ill-formed, but interned") False
        (Nothing, Just _) -> check (what ++ ": well-formed, but refused") False
        (Just fs, Just s) -> do
          check (what ++ ": spells " ++ show s) (getFString fs == s)
          check (what ++ ": is the entry of mkFString") (fs == mkFString s)
          check (what ++ ": gives its bytes back")
                (fstringUtf8 fs == Just (SBS.toShort bs))
    -- the bytes of a generated name find the generated entry
    forM_ generated $ \(tag, n) ->
      check ("generated " ++ tag ++ " " ++ show n ++ ": found by its bytes")
            (mkFStringUtf8 (BS.pack (encode ("_" ++ tag ++ show n))) ==
               Just (enumFString tag n))
    -- a spelling made from bytes is interned when it is first used
    let name = "utf8 bytes: a spelling not interned before"
        made = mkFStringUtf8 (BS.pack (encode name))
    n0 <- internCount
    check "well-formed bytes make a spelling" (made /= Nothing)
    n1 <- internCount
    check "mkFStringUtf8 interns nothing before the spelling is used" (n1 == n0)
    forM_ made $ \f -> do
      _ <- evaluate (f == f)
      n2 <- internCount
      check "the spelling is interned when it is used" (n2 == n0 + 1)
      check "it is the entry of its String" (f == mkFString name)
      n3 <- internCount
      check "and no second entry is made" (n3 == n2)
    putStrLn "utf8 bytes: ok"

spellings :: [String]
spellings =
    [ "", "a", "ab", "_x1", "\0", "a\0b"
    , "\x7F", "\x80", "\x7FF", "\x800", "\xFFFF", "\x10000", "\x10FFFF"
    , "\xD7FF", "\xE000", "caf\xE9", "x\x3BBy", "\x20AC", "ab\x1F600z"
    , "\xD800", "\xDBFF", "\xDC00", "\xDFFF", "a\xD83D", "\xD83D\xDE00"
    , "\xD83Dz", "\xECFF\xD800", "\xED\xA0\x80"
    , "_tctyvar", "_tctyvar5", "_tctyvar05", "_tcdict10x", "tctemp7" ]

generated :: [(String, Int)]
generated = [ (tag, n) | tag <- ["tctyvar", "tcdict", "tctemp"]
                       , n <- [0, 7, 10, 123456789] ]

surrogate :: Char -> Bool
surrogate c = c >= '\xD800' && c <= '\xDFFF'

-- Every sequence of one and of two bytes.
short :: [[Word8]]
short = [ [a] | a <- [0 ..] ] ++ [ [a, b] | a <- [0 ..], b <- [0 ..] ]

-- Three and four bytes: each lead byte from 0xC0, with the following
-- bytes at the ends of each range of the table and one step outside.
longer :: [[Word8]]
longer = [ [a, b, c] | a <- [0xC0 ..], b <- edges, c <- edges ] ++
         [ [a, b, c, d] | a <- [0xE0 ..], b <- edges, c <- edges, d <- edges ]
  where edges = [0x00, 0x7F, 0x80, 0x8F, 0x90, 0x9F, 0xA0, 0xBF, 0xC0, 0xFF]

-- Well-formed and ill-formed sequences next to each other.
joined :: [[Word8]]
joined = [ x ++ y | x <- parts, y <- parts ] ++
         [ encode "_tctyvar" ++ x | x <- parts ]
  where parts = [ [0x41], [0x00], [0xC3, 0xA9], [0xE2, 0x82, 0xAC]
                , [0xF0, 0x9F, 0x98, 0x80], [0xED, 0x9F, 0xBF]
                , [0xED, 0xA0, 0x80], [0xC3], [0xE2, 0x82], [0xF0, 0x9F, 0x98]
                , [0x80], [0xC0, 0x80], [0xF4, 0x90, 0x80, 0x80], [0x35] ]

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

-- The String of well-formed UTF-8, by the table of the Unicode Standard
-- (Table 3-7, Well-Formed UTF-8 Byte Sequences); Nothing if ill-formed.
decode :: [Word8] -> Maybe String
decode [] = Just []
decode (a : rest)
    | a <= 0x7F = one 0 (val a) rest []
    | a >= 0xC2 && a <= 0xDF = one 1 (val a .&. 0x1F) rest [(0x80, 0xBF)]
    | a == 0xE0 = one 2 (val a .&. 0x0F) rest [(0xA0, 0xBF), (0x80, 0xBF)]
    | a >= 0xE1 && a <= 0xEC = one 2 (val a .&. 0x0F) rest [(0x80, 0xBF), (0x80, 0xBF)]
    | a == 0xED = one 2 (val a .&. 0x0F) rest [(0x80, 0x9F), (0x80, 0xBF)]
    | a >= 0xEE && a <= 0xEF = one 2 (val a .&. 0x0F) rest [(0x80, 0xBF), (0x80, 0xBF)]
    | a == 0xF0 = one 3 (val a .&. 0x07) rest [(0x90, 0xBF), (0x80, 0xBF), (0x80, 0xBF)]
    | a >= 0xF1 && a <= 0xF3 = one 3 (val a .&. 0x07) rest [(0x80, 0xBF), (0x80, 0xBF), (0x80, 0xBF)]
    | a == 0xF4 = one 3 (val a .&. 0x07) rest [(0x80, 0x8F), (0x80, 0xBF), (0x80, 0xBF)]
    | otherwise = Nothing
  where
    val = fromIntegral :: Word8 -> Int
    one :: Int -> Int -> [Word8] -> [(Word8, Word8)] -> Maybe String
    one _ n bs [] = fmap (chr n :) (decode bs)
    one k n (b : bs) ((lo, hi) : ranges)
        | b >= lo && b <= hi = one k (shiftL n 6 .|. (val b .&. 0x3F)) bs ranges
    one _ _ _ _ = Nothing

check :: String -> Bool -> IO ()
check what ok = unless ok $ do putStrLn ("FAIL: " ++ what)
                               exitFailure
