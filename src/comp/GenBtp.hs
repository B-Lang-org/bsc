{-# OPTIONS_GHC -Werror -fwarn-incomplete-patterns #-}
module GenBtp(BtpFile(..), genBtpFile, readBtpFile, readBtpFileStrict,
              readBtpStatus, btpMatches) where

-- The .btp file: the typed package that -check-only writes after
-- typecheck.  See bsc.hs (writeCheck).

import qualified Control.Exception as CE
import qualified Data.ByteString as B
import qualified Data.ByteString.Builder as BB
import qualified Data.ByteString.Lazy as BL
import Data.Maybe(isJust)
import Data.Word(Word64)
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import System.IO(IOMode(ReadMode), withBinaryFile)

import Position(noPosition)
import Id(Id)
import Error(ErrMsg(..), ErrorHandle, bsError, Diagnostic(..))
import BinData
import GenBin(CPackageBin(..))
import FileIOUtil(writeFileBuilderCatch)

-- .btp file tag -- change this whenever the .btp format changes
header :: [Byte]
header = B.unpack $ TE.encodeUtf8 $ T.pack "bsc-btp-20261229-2"

headerBS :: B.ByteString
headerBS = B.pack header

data BtpFile = BtpFile
    { btp_name        :: Id
      -- the files the check read: the import closure with each
      -- package's .bi hash (as in a .bi file), or, for a check of a .bup,
      -- the package with the hash of its .bup
    , btp_imports     :: [(Id, String)]
      -- whether the check passed: False when typecheck reported errors
      -- and continued (-continue-after-errors)
    , btp_ok          :: Bool
      -- everything reported, in order
    , btp_diagnostics :: [Diagnostic]
      -- the typechecked package (before simplification and dictionary
      -- lifting), with poisoned definitions where typecheck failed and
      -- continued; imported signatures are references (CPackageBin)
    , btp_package     :: CPackageBin
    }

instance Bin Diagnostic where
    writeBytes (Diagnostic tag sev pos txt) = do toBin tag; toBin sev; toBin pos; toBin txt
    readBytes = do tag <- fromBin; sev <- fromBin; pos <- fromBin; txt <- fromBin
                   return (Diagnostic tag sev pos txt)

instance Bin BtpFile where
    writeBytes (BtpFile n is ok ds pkg) =
        section "BtpFile" $ do toBin n; toBin is; toBin ok; toBin ds; toBin pkg
    readBytes = do n <- fromBin; is <- fromBin; ok <- fromBin; ds <- fromBin
                   pkg <- fromBin
                   return (BtpFile n is ok ds pkg)

-- The tag, a status byte (btp_ok, so that an importer can read it
-- without decoding the rest), the semantic flag fingerprint and
-- one format 2 BinData container
genBtpFile :: ErrorHandle -> String -> Word64 -> BtpFile -> IO ()
genBtpFile errh fn flags btp = do
    bs <- encodeV2 btp
    writeFileBuilderCatch errh fn
        (BB.byteString headerBS <> BB.word8 (if btp_ok btp then 1 else 0) <>
         BB.word64LE flags <> BB.lazyByteString bs)

readBtpFile :: ErrorHandle -> String -> B.ByteString -> IO BtpFile
readBtpFile = readBtpWith False

-- Everything decoded and validated at once (for tools that print it)
readBtpFileStrict :: ErrorHandle -> String -> B.ByteString -> IO BtpFile
readBtpFileStrict = readBtpWith True

readBtpWith :: Bool -> ErrorHandle -> String -> B.ByteString -> IO BtpFile
readBtpWith strict errh nm s =
    let payload = B.drop prefixLength s
    in case status s of
         Nothing -> bsError errh [(noPosition, EBinFileVerMismatch nm)]
         Just _ | strict -> CE.evaluate (decodeStrict payload)
                | otherwise -> return (decode payload)

prefixLength :: Int
prefixLength = B.length headerBS + 1 + 8

-- A valid prefix must be followed by some payload.
status :: B.ByteString -> Maybe Bool
status s
    | B.length s <= prefixLength || not (headerBS `B.isPrefixOf` s) = Nothing
    | otherwise = case B.index s (B.length headerBS) of
                    0 -> Just False
                    1 -> Just True
                    _ -> Nothing

readPrefix :: FilePath -> IO B.ByteString
readPrefix fn = CE.handle ioErr $ withBinaryFile fn ReadMode $ \h ->
    B.hGet h (prefixLength + 1)
  where ioErr :: CE.IOException -> IO B.ByteString
        ioErr _ = return B.empty

-- Importers need only the status. Incremental builds also need the
-- flags of the previous check, even if its .bup is no longer present.
readBtpStatus :: FilePath -> IO (Maybe Bool)
readBtpStatus fn = status <$> readPrefix fn

btpMatches :: Word64 -> FilePath -> IO Bool
btpMatches flags fn = do
    s <- readPrefix fn
    let expected = BL.toStrict (BB.toLazyByteString (BB.word64LE flags))
        stored = B.take 8 (B.drop (B.length headerBS + 1) s)
    return (isJust (status s) && stored == expected)
