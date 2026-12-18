module ErrorUtil (internalError, tryInternalError) where

-- import Pretty        -- causes loops
import System.IO(hPutStr, stderr)
import System.IO.Unsafe(unsafePerformIO)
import System.Exit(exitWith, ExitCode(..))
import Control.Exception(Exception, throwIO, try, bracket)
import Data.IORef(IORef, newIORef, readIORef, writeIORef)

import Version(bscVersionStr)

{-# NOINLINE internalError #-}
--
-- This module contains very basic *internal* error facilities,
-- so that packages such as Util and IntegerUtil can use basic
-- error functions, while Error can import those packages without
-- circular dependency.
--

-- This is called from anywhere, even when not in the IO monad
internalError :: String -> a
internalError = unsafePerformIO . safeInternalError

-- An internal error that was raised inside tryInternalError
newtype InternalErrorCall = InternalErrorCall String

instance Show InternalErrorCall where
    show (InternalErrorCall msg) = "internal error: " ++ msg

instance Exception InternalErrorCall

{-# NOINLINE internalErrorIsReturned #-}
internalErrorIsReturned :: IORef Bool
internalErrorIsReturned = unsafePerformIO (newIORef False)

-- Run an action in which a call of internalError is returned as a value
-- (Left with its message) instead of being reported.  This is for readers
-- of files that the compiler can write again: a damaged file is then a
-- reason to regenerate it, not a compiler failure.  The action has to
-- force everything it reads before it returns.
tryInternalError :: IO a -> IO (Either String a)
tryInternalError act = do
    res <- bracket (do prev <- readIORef internalErrorIsReturned
                       writeIORef internalErrorIsReturned True
                       return prev)
                   (writeIORef internalErrorIsReturned)
                   (\ _ -> try act)
    return $ case res of
               Left (InternalErrorCall msg) -> Left msg
               Right x -> Right x

safeInternalError :: String -> IO a
safeInternalError msg_data = do
    returned <- readIORef internalErrorIsReturned
    if returned
      then throwIO (InternalErrorCall msg_data)
      else reportInternalError msg_data

reportInternalError :: String -> IO a
reportInternalError msg_data =
    let title = "Internal Bluespec Compiler Error"
        desc1 = "Please report this failure to the BSC developers, by opening a ticket\n" ++
                "in the issue database: https://github.com/B-Lang-org/bsc/issues\n"
        desc2 = "The following internal error message should be included in your\n" ++
                "correspondence along with any other relevant details:\n"
        ver = bscVersionStr True ++ "\n"
{- pretty-printing causes reference loops here.
        msg_doc = (text title) <> (char ':') $$
                  nest 2 ((s2par desc1) $$
                          (s2par desc2) $$
                          nest 2 (s2par msg_data))
        msg_str = pretty 78 78 msg_doc
 -}
        msg_str = title ++ ":\n" ++ desc1 ++ desc2 ++ ver ++ msg_data ++ "\n"
    in
        hPutStr stderr msg_str >>
        exitWith (ExitFailure 1)
