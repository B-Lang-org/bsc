-- RestoreTableReject.hs MODE TABLE: withRestoredInterns and
-- restoreInternTable refuse a table that cannot be read or restored, in a
-- fresh process for each MODE:
--   missing       no file is at the path
--   malformed     TABLE cut short
--   noncanonical  TABLE with its first id padded with a zero
--   invalid       a table in the written form that is no intern table: it
--                 has one spelling twice
--   late          TABLE itself, after a string is interned
-- The refusal is an IOError naming the path (from restoreInternTable, a
-- Left), the action does not run and nothing is interned.  Then, except
-- in mode late, TABLE restores and the action runs.
import Control.Exception(IOException, evaluate, try)
import Control.Monad(unless)
import qualified Data.ByteString.Char8 as BC
import Data.Either(isLeft)
import Data.IORef(newIORef, readIORef, writeIORef)
import Data.List(isInfixOf)
import System.Environment(getArgs)
import System.Exit(exitFailure)

import InternRestore(restoreInternTable, withRestoredInterns)
import SpeedyString(fromString, internCount)

main :: IO ()
main = do
    args <- getArgs
    case args of
      [mode, table] -> run mode table
      _ -> failed "usage: RestoreTableReject.hs MODE TABLE"

run :: String -> FilePath -> IO ()
run mode table = do
    bytes <- BC.readFile table
    bad <- case mode of
      "missing" -> return "no-such.intern.json"
      "malformed" -> do
        let path = "RestoreTableReject.malformed.intern.json"
        BC.writeFile path (BC.take (BC.length bytes `div` 2) bytes)
        return path
      "noncanonical" -> do
        let path = "RestoreTableReject.noncanonical.intern.json"
            (start, rest) = BC.breakSubstring (BC.pack "\n[0,") bytes
        check "the table has an entry 0" (not (BC.null rest))
        BC.writeFile path (BC.concat [start, BC.pack "\n[00,", BC.drop 4 rest])
        return path
      "invalid" -> do
        let path = "RestoreTableReject.invalid.intern.json"
        BC.writeFile path (BC.pack ("{\"internNextId\":2,\"internEntries\":[" ++
                                    "\n[0,\"a\"],\n[1,\"a\"]\n]}\n"))
        return path
      "late" -> do
        _ <- evaluate (fromString "interned before the restore")
        return table
      _ -> failed ("no mode " ++ mode)

    before <- internCount
    ran <- newIORef False
    r <- try (withRestoredInterns bad (writeIORef ran True))
    putStrLn (mode ++ ": " ++ either show (const "restored") r)
    check "the refusal is an IOError naming the path"
          (case r of
             Left e -> (bad ++ ": ") `isInfixOf` show (e :: IOException)
             Right () -> False)
    readIORef ran >>= check "the action did not run" . not
    r' <- restoreInternTable bad
    check "restoreInternTable returns a Left" (isLeft r')
    after <- internCount
    check "a refused restore interns nothing" (after == before)

    unless (mode == "late") $ do
      withRestoredInterns table (writeIORef ran True)
      readIORef ran >>= check "the table then restores, and the action runs"
      n <- internCount
      check "the table is restored" (n > 0)

check :: String -> Bool -> IO ()
check what ok = unless ok (failed what)

failed :: String -> IO a
failed what = do putStrLn ("FAIL: " ++ what)
                 exitFailure
