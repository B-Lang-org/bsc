{-# LANGUAGE ForeignFunctionInterface #-}
module FSTRead(readFST) where

-- Read an FST waveform file into the VCD command representation:
-- the hierarchy as Scope/UpScope/Var commands, the timescale, and the
-- value changes as Timestamp/Change commands.  This lets tools built
-- on the VCD representation (the WaveCheck engine behind vcdcheck
-- and fstcheck) work on FST files.
--
-- The FST reading is done by libfst (the src/vendor/libfst
-- submodule), which is compiled into the executable; fstscopes_hier.c
-- provides flat accessors for libfst's fstHier record, which contains
-- a union that the FFI cannot express.
--
-- libfst delivers value changes through a callback, so the change
-- stream is materialized in memory (unlike VCD text, which is parsed
-- lazily); this reader is suited to testsuite-sized files.

import VCD

import Control.Exception(bracket)
import Control.Monad(when)
import Data.IORef
import qualified Data.Map as M
import Data.Word(Word32, Word64)
import Foreign.Ptr
import Foreign.C.Types
import Foreign.C.String

data FstReader
data FstHier

foreign import ccall unsafe "fstReaderOpen"
    fstReaderOpen :: CString -> IO (Ptr FstReader)
foreign import ccall unsafe "fstReaderClose"
    fstReaderClose :: Ptr FstReader -> IO ()
foreign import ccall unsafe "fstReaderIterateHierRewind"
    fstReaderIterateHierRewind :: Ptr FstReader -> IO CInt
foreign import ccall unsafe "fstReaderIterateHier"
    fstReaderIterateHier :: Ptr FstReader -> IO (Ptr FstHier)
foreign import ccall unsafe "fstReaderGetEndTime"
    fstReaderGetEndTime :: Ptr FstReader -> IO Word64
foreign import ccall unsafe "fstReaderGetTimescale"
    fstReaderGetTimescale :: Ptr FstReader -> IO CSChar
foreign import ccall unsafe "fstReaderSetFacProcessMaskAll"
    fstReaderSetFacProcessMaskAll :: Ptr FstReader -> IO ()

-- The value-change callback: (user data, time, handle, value chars)
type ValueCB = Ptr () -> Word64 -> Word32 -> Ptr CChar -> IO ()

foreign import ccall "wrapper"
    mkValueCB :: ValueCB -> IO (FunPtr ValueCB)

-- Value-change iteration is callback-driven (the last argument is an
-- optional FILE* for fstapi's own VCD regeneration, unused here)
foreign import ccall "fstReaderIterBlocks"
    fstReaderIterBlocks :: Ptr FstReader -> FunPtr ValueCB -> Ptr ()
                        -> Ptr () -> IO CInt

-- flat accessors from fstscopes_hier.c
foreign import ccall unsafe "bsc_fsthier_kind"
    hierKind :: Ptr FstHier -> IO CInt
foreign import ccall unsafe "bsc_fsthier_scope_name"
    hierScopeName :: Ptr FstHier -> IO CString
foreign import ccall unsafe "bsc_fsthier_var_name"
    hierVarName :: Ptr FstHier -> IO CString
foreign import ccall unsafe "bsc_fsthier_var_length"
    hierVarLength :: Ptr FstHier -> IO CUInt
foreign import ccall unsafe "bsc_fsthier_var_handle"
    hierVarHandle :: Ptr FstHier -> IO Word32
foreign import ccall unsafe "bsc_fsthier_var_kind"
    hierVarKind :: Ptr FstHier -> IO CInt

-- The variables whose values are not bit vectors, by handle:
-- True for a real number, False for a string
type KindMap = M.Map Integer Bool

-- Read an FST file as a list of VCD commands.
-- Returns Nothing if the file cannot be opened or its hierarchy cannot
-- be read (libfst opens a file that was cut short when the header is
-- intact).
readFST :: FilePath -> IO (Maybe VCD)
readFST fname =
  bracket (withCString fname fstReaderOpen) closeReader $ \ctx ->
    if (ctx == nullPtr)
    then return Nothing
    else do ok <- fstReaderIterateHierRewind ctx
            if (ok == 0)
              then return Nothing
              else do ts <- getTimescale ctx
                      (hier, kinds) <- getHierarchy ctx
                      chgs <- getChanges ctx
                      end <- fstReaderGetEndTime ctx
                      return $ Just (ts : hier ++ [EndDefs] ++
                                     toCmds kinds end Nothing chgs)
  where closeReader ctx = when (ctx /= nullPtr) $ fstReaderClose ctx

-- FST stores the timescale as a power-of-ten exponent; the VCD
-- representation is a magnitude (1/10/100) and a positive decade
-- (ns is 9, us is 6, ...)
getTimescale :: Ptr FstReader -> IO VCDCmd
getTimescale ctx = do
  e <- fstReaderGetTimescale ctx
  let ex = toInteger e
      unit_exp = 3 * (ex `div` 3)
      mag = 10 ^ (ex - unit_exp)
  return $ Timescale mag (negate unit_exp)

getHierarchy :: Ptr FstReader -> IO ([VCDCmd], KindMap)
getHierarchy ctx = loop id M.empty
  where
    loop acc kinds = do
      h <- fstReaderIterateHier ctx
      if (h == nullPtr)
        then return (acc [], kinds)
        else do kind <- hierKind h
                case kind of
                  0 -> do name <- hierScopeName h >>= peekCString
                          loop (acc . (Scope Module name :)) kinds
                  1 -> loop (acc . (UpScope :)) kinds
                  2 -> do name <- hierVarName h >>= peekCString
                          len <- hierVarLength h
                          handle <- hierVarHandle h
                          vkind <- hierVarKind h
                          let code = toInteger handle
                              (typ, kinds') =
                                  case vkind of
                                    1 -> (Float, M.insert code True kinds)
                                    2 -> (Reg, M.insert code False kinds)
                                    _ -> (Reg, kinds)
                              cmd = Var typ (toInteger len) code
                                        (stripRange name)
                          loop (acc . (cmd :)) kinds'
                  _ -> loop acc kinds

-- Some FST writers append an array range to variable names
-- ("sig [7:0]"); strip it, matching how VCD names are handled
stripRange :: String -> String
stripRange name =
    case (reverse name) of
      (']':rest) -> case (span (/= '[') rest) of
                      (_, '[':' ':base) -> reverse base
                      (_, '[':base)     -> reverse base
                      _                 -> name
      _          -> name

getChanges :: Ptr FstReader -> IO [(Word64, Integer, String)]
getChanges ctx = do
  accum <- newIORef []
  let record _ t handle valp = do
        val <- peekCString valp
        modifyIORef' accum ((t, toInteger handle, val) :)
  bracket (mkValueCB record) freeHaskellFunPtr $ \cb -> do
    fstReaderSetFacProcessMaskAll ctx
    _ <- fstReaderIterBlocks ctx cb nullPtr nullPtr
    return ()
  entries <- readIORef accum
  return (reverse entries)

-- Convert the (time, handle, value) entries into Timestamp/Change
-- commands; the callback delivers them in time order.  The end time
-- of the file closes the stream when it is later than the last
-- change, as the last time stamp of a VCD file does.
toCmds :: KindMap -> Word64 -> Maybe Word64
       -> [(Word64, Integer, String)] -> [VCDCmd]
toCmds _ end prev [] =
    if (maybe True (< end) prev) then [Timestamp (toInteger end)] else []
toCmds kinds end prev ((t, code, val) : rest) =
    let cmds = toCmds kinds end (Just t) rest
        chgs = case (M.lookup code kinds) of
                 Just False -> cmds  -- a string has no VCD value
                 mkind      -> toChange (mkind == Just True) code val : cmds
    in if (prev == Just t)
       then chgs
       else Timestamp (toInteger t) : chgs

-- A bit vector's value has one character per bit ('0', '1', 'x', 'z',
-- ...), most-significant bit first, at the declared width; a real
-- variable's value is the printed number.  The text alone does not
-- tell the two apart (the real 10 is printed as "10"), so the kind
-- comes from the variable's declaration.
toChange :: Bool -> Integer -> String -> VCDCmd
toChange True code cs =
    case reads cs of
      [(d, "")] -> Change (code, Real d)
      _         -> VCDErr "bad real value" cs
toChange False code [c] | isBitChar c = Change (code, Scalar (toBit c))
toChange False code cs
    | not (null cs) && all isBitChar cs = Change (code, Vector (map toBit cs))
toChange False _ cs = VCDErr "bad value" cs

isBitChar :: Char -> Bool
isBitChar c = c `elem` "01xXzZhHlLuUwW-"

toBit :: Char -> VCDBitType
toBit '0' = Logic False
toBit '1' = Logic True
toBit 'z' = Z
toBit 'Z' = Z
toBit _   = X
