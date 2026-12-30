-- RestoreDecode.hs MODE TABLE BO: decodes BO in a process that restored
-- TABLE.  In mode "same" TABLE is the table of the compile that wrote BO,
-- and the decoding interns no string: each name in BO is in the table,
-- under the id it had in that compile.  In mode "other" TABLE is another
-- table, and the decoding interns the names that table lacks.
import Control.Monad(unless)
import qualified Data.ByteString as B
import System.Environment(getArgs)
import System.Exit(exitFailure)

import Error(initErrorHandle)
import Eval(deepseq)
import GenBin(readBinFileStrict)
import ISyntax(IPackage)
import InternRestore(withRestoredInterns)
import SpeedyString(internCount)

main :: IO ()
main = do
    [mode, table, bo] <- getArgs
    withRestoredInterns table $ do
      before <- internCount
      errh <- initErrorHandle
      bytes <- B.readFile bo
      (bi, bosig, ipkg, hash) <- readBinFileStrict errh bo bytes
      after <- (bi, bosig, ipkg :: IPackage (), hash) `deepseq` internCount
      let ok = case mode of
                 "same" -> after == before
                 "other" -> after > before
                 _ -> False
      unless ok $ do
        putStrLn ("FAIL: " ++ mode ++ ": " ++ show before ++
                  " strings are interned after the restore and " ++
                  show after ++ " after decoding " ++ bo)
        exitFailure
