-- ReadInternTable.hs TABLE SYNTHETIC SURROGATES: readInternTable accepts
-- TABLE and exactly the bytes renderInternTable writes, and rejects every
-- other form of a table; writes a table of awkward spellings to SYNTHETIC
-- and one of surrogate Chars to SURROGATES, for RestoreRoundTrip.hs.
import Control.Monad(forM_, unless)
import qualified Data.ByteString.Builder as BB
import qualified Data.ByteString.Lazy.Char8 as BLC
import Data.Either(isLeft)
import Data.List(isPrefixOf)
import System.Environment(getArgs)
import System.Exit(exitFailure)

import InternRestore(decodeInternTable, readInternTable)
import SpeedyString(InternSnapshot(..), renderInternTable)

main :: IO ()
main = do
    [table, synthetic, surrogates] <- getArgs
    r <- readInternTable table
    case r of
      Left problem -> do putStrLn ("FAIL: " ++ table ++ ": " ++ problem)
                         exitFailure
      Right snap -> check "the table is not empty" (internNextId snap > 0)
    missing <- readInternTable "no-such.intern.json"
    report "missing file" missing
    check "a missing file is rejected" (isLeft missing)

    bytes <- rendered awkward
    check "awkward spellings round-trip"
          (decodeInternTable bytes == Right awkward)
    BLC.writeFile synthetic bytes

    let text = BLC.unpack bytes
    forM_ (variants text ++ others text) $ \(what, t) -> do
      let v = decode t
      report what v
      check ("rejected: " ++ what) (isLeft v)

    -- renderInternTable writes a surrogate Char (from a file name the
    -- locale cannot decode, for one) as an escape of its own, and the
    -- reader gives the Char back
    lone <- rendered lonely
    check "lone surrogate escapes round-trip"
          (decodeInternTable lone == Right lonely)
    BLC.writeFile surrogates lone

    empty <- rendered (InternSnapshot 0 [])
    check "an empty table round-trips"
          (decodeInternTable empty == Right (InternSnapshot 0 []))

    -- a problem names its line and byte
    let small = "{\"internNextId\":2,\"internEntries\":[\n[0,\"a\"],\n[1,\"b\"]\n]}\n"
    check "the small table is a table" (not (isLeft (decode small)))
    forM_ [ ("a difference", sub "\"b\"" "\"\\u0062\"" small,
             "line 3 (byte 49) differs from the table's form")
          , ("a problem of form", sub "[1," "[1;" small,
             "line 3 (byte 47): expected ")
          , ("a table cut short", take 50 small,
             "line 3 (byte 50): the table ends inside a spelling")
          , ("text after the table", small ++ "x",
             "line 5 (byte 56): text after the table")
          , ("an id past the largest Int",
             sub "[1," "[9223372036854775808," small,
             "line 3 (byte 46): a number too large to be an id")
          , ("an escape in upper case", sub "\"b\"" "\"\\u00E9\"" small,
             "line 3 (byte 49): an escape that ")
          , ("a raw DEL", sub "\"b\"" "\"\DEL\"" small,
             "line 3 (byte 49): byte 127 in a spelling")
          , ("a raw control character", sub "\"b\"" "\"\x01\"" small,
             "line 3 (byte 49): byte 1 in a spelling")
          ] $ \(what, t, message) -> do
      let v = decode t
      report what v
      check (what ++ " is reported as " ++ show message)
            (either (message `isPrefixOf`) (const False) v)

-- Control characters, quote and backslash, DEL, Latin-1, a BMP symbol,
-- U+FFFF, a character outside the BMP (a surrogate pair in JSON), and
-- generated spellings (the typechecker's names and ITransform's CSE
-- names), canonical and not.
awkward :: InternSnapshot
awkward = InternSnapshot (length ss) (zip [0 ..] ss)
  where ss = [ "", "plain", "a/b", "q\"b\\s", "\n\r\t\x01\x1F", "\DEL", "\xE9\xFF"
             , "\x2218", "\xFFFF", "\x1F600", "_tctyvar3", "_tcdict0"
             , "_tctemp12", "_tctyvar03", "__i7", "__j0", "__i07", "__j"
             , "___i3", "__j999999999999999", "__i1000000000000000", " " ]

-- Other forms of the same table, or valid JSON that is not a valid table.
variants :: String -> [(String, String)]
variants t =
    [ ("an extra key", sub "{\"internNextId\"" "{\"x\":1,\"internNextId\"" t)
    , ("no internNextId", sub "\"internNextId\":22," "" t)
    , ("keys reordered", reordered)
    , ("a space after a colon", sub "\"internNextId\":" "\"internNextId\": " t)
    , ("no final newline", take (length t - 1) t)
    , ("trailing text", t ++ "x")
    , ("an id written 1.0", sub "\n[1," "\n[1.0," t)
    , ("an id written 1e0", sub "\n[1," "\n[1e0," t)
    , ("a count written 22.0", sub ":22," ":22.0," t)
    , ("an escaped letter", sub "\"plain\"" "\"pl\\u0061in\"" t)
    , ("an escaped slash", sub "\"a/b\"" "\"a\\/b\"" t)
    , ("a control character in hex case", sub "\\u001f" "\\u001F" t)
    , ("a raw character outside the BMP", sub "\\ud83d\\ude00" "\x1F600" t)
    , ("an entry of three elements", sub "\n[1,\"plain\"]" "\n[1,\"plain\",0]" t)
    , ("an id that is a string", sub "\n[1," "\n[\"1\"," t)
    , ("a spelling that is a number", sub "\n[1,\"plain\"]" "\n[1,7]" t)
    , ("a repeated spelling", sub "\"plain\"" "\"a/b\"" t)
    , ("ids out of order", sub "\n[2,\"a/b\"]" "\n[3,\"a/b\"]" t)
    , ("a count too large", sub ":22," ":23," t)
    , ("an entry missing", sub ",\n[21,\" \"]" "" t)
    , ("a negative count", sub ":22," ":-1," t)
    ]
  where
    reordered =
        let rest = drop (length "{\"internNextId\":22,") t
            body = take (length rest - 2) rest  -- the entries, without "}\n"
        in  "{" ++ body ++ ",\"internNextId\":22}\n"

-- replace the first occurrence, which must exist
sub :: String -> String -> String -> String
sub old new s = go s
  where go [] = error ("no " ++ show old)
        go r@(c : cs) | take (length old) r == old = new ++ drop (length old) r
                      | otherwise = c : go cs

-- Numbers in other spellings (no reader may raise ten to the exponents
-- here), a repeated key, and characters in an escape or a byte that
-- renderInternTable does not use for them.
others :: String -> [(String, String)]
others t =
    [ ("an id padded with a zero", sub "\n[1," "\n[01," t)
    , ("an id too large for an Int", sub "\n[1," "\n[9223372036854775808," t)
    , ("an id with a huge exponent",
       sub "\n[1," "\n[10e9223372036854775807," t)
    , ("an id with a huge negative exponent",
       sub "\n[1," "\n[1.5e-9223372036854775808," t)
    , ("a count with a huge exponent",
       sub ",\"internEntries\"" "e9223372036854775807,\"internEntries\"" t)
    , ("a repeated key",
       sub "{\"internNextId\":" "{\"internNextId\":0,\"internNextId\":" t)
    , ("a comma after the last entry", sub "\n]}" ",\n]}" t)
    , ("a newline escaped in hex", sub "\\n\\r" "\\u000a\\r" t)
    , ("a raw control character", sub "\\u0001" "\x01" t)
    , ("a raw DEL", sub "\\u007f" "\DEL" t)
    ]

-- Surrogate Chars that are not a high one then a low one (which
-- renderInternTable refuses): alone, at either end, and low before high.
lonely :: InternSnapshot
lonely = InternSnapshot (length ss) (zip [0 ..] ss)
  where ss = [ "a", "x\xDC80y", "\xD800", "\xDBFFz", "\xDCC3\xDCA9"
             , "\xDC00\xD800" ]

decode :: String -> Either String InternSnapshot
decode = decodeInternTable . BB.toLazyByteString . BB.stringUtf8

-- the table of a snapshot that renders
rendered :: InternSnapshot -> IO BLC.ByteString
rendered snap =
    case renderInternTable snap of
      Left problem -> do putStrLn ("FAIL: " ++ problem)
                         exitFailure
      Right bytes -> return bytes

report :: String -> Either String a -> IO ()
report what r = putStrLn (what ++ ": " ++ either id (const "accepted") r)

check :: String -> Bool -> IO ()
check what ok = unless ok $ do putStrLn ("FAIL: " ++ what)
                               exitFailure
