module StaleUtils ( getModTime, allFreshVs ) where

import System.Posix.Files
import Data.Time.Clock.POSIX(POSIXTime)
import System.IO.Error(catchIOError)

-- Shared primitives for the generated-file staleness checks of the
-- linking stage: Bluesim object reuse (SimFileUtils) and Verilog reuse
-- (VFileUtils) both decide "regenerate or reuse" by comparing a source
-- artifact's time against its products'.  The conventions live here so
-- the two checks agree: a missing product is never fresh, and equal
-- timestamps are fresh.  (The -u recompilation check in Depend has a
-- clock and a rule of its own.)

-- modification time of a file, or Nothing if it does not exist (or
-- cannot be examined).  The time has the resolution of the file system,
-- so that a source written a fraction of a second after its product
-- counts as newer.
getModTime :: FilePath -> IO (Maybe POSIXTime)
getModTime f =
    (getFileStatus f >>= return . Just . modificationTimeHiRes)
        `catchIOError` (\ _ -> return Nothing)

-- are all the products at least as new as the source?
-- (a missing product, or a missing source, is not fresh)
allFreshVs :: FilePath -> [FilePath] -> IO Bool
allFreshVs source products = do
    msrc <- getModTime source
    case msrc of
      Nothing -> return False
      Just st -> do mprods <- mapM getModTime products
                    return $ all (maybe False (>= st)) mprods
