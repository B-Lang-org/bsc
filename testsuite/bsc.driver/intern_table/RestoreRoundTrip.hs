-- RestoreRoundTrip.hs TABLE OUT: restore TABLE in this fresh process,
-- check that its spellings intern to themselves in table order and that
-- later names follow them, write the table snapshotted after restoring to
-- OUT, and check that OUT is TABLE byte for byte.
import Control.Exception(evaluate)
import Control.Monad(unless)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Lazy as BL
import System.Environment(getArgs)
import System.Exit(exitFailure)

import InternRestore(readInternTable, withRestoredInterns)
import SpeedyString(InternSnapshot(..), fromString, toString, internCount,
                    snapshotInternState, renderInternTable)

main :: IO ()
main = do
    [table, out] <- getArgs
    expected <- readInternTable table >>= either (failed . ((table ++ ": ") ++)) return
    withRestoredInterns table $ do
        snap <- snapshotInternState
        check "the snapshot after restoring is the table" (snap == expected)
        let spellings = map snd (internEntries expected)
            ss = map fromString spellings
        check "restored spellings compare in table order"
              (and (zipWith (<) ss (drop 1 ss)))
        check "restored spellings spell themselves" (map toString ss == spellings)
        n <- internCount
        check "interning restored spellings adds nothing"
              (n == internNextId expected)
        either failed (BL.writeFile out) (renderInternTable snap)

        -- a plain and a generated spelling that no table here holds
        plain <- evaluate (fromString "RestoreRoundTrip.hs, after the restore")
        generated <- evaluate (fromString "_tctyvar987654321")
        n' <- internCount
        check "names interned after the restore follow the table's, in order"
              (all (< plain) ss && plain < generated &&
               n' == internNextId expected + 2)

    -- the files themselves: compare_file (the .exp's) ignores white space
    before <- BS.readFile table
    after <- BS.readFile out
    check "the table written after restoring is the table, byte for byte"
          (after == before)

check :: String -> Bool -> IO ()
check what ok = unless ok (failed what)

failed :: String -> IO a
failed what = do putStrLn ("FAIL: " ++ what)
                 exitFailure
