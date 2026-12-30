module VFileUtils ( partitionStaleVerilogMods, touchVFiles ) where

import Flags(Flags(..))
import ABin(ABinModInfo(..))
import ASyntax(apkg_name)
import Pragma(PProp(..))
import Id(unQualId, getIdString)
import FileNameUtil(genFileName, mkVName, getFullFilePath, getRelativeFilePath,
                    mangleFileName, verSuffix)
import StaleUtils(allFreshVs, getModTime)
import VFileName

import Control.Monad(when)
import Data.List(unzip4)
import Data.Maybe(isJust)
import System.Directory(doesFileExist, removeFile)
import System.IO.Error(catchIOError)
import System.Posix.Files(touchFile)

-- Check whether generated Verilog files are up to date with respect to
-- their elaborated (.ba) files.  The Verilog analogue of SimFileUtils,
-- built on the same StaleUtils conventions, with deliberate differences:
--   * no transitive invalidation: a parent's .v refers to child modules
--     by name only, so a stale child never invalidates a fresh parent
--   * no version check: a .ba that loads is current-version by
--     construction (decodeABin rejects other versions when it is read)
--   * no options descriptor: none is needed, because the flags that
--     decide the generated text are taken from the .ba (see vGenMods)

-- Decide, for each module of a design, what a link does about its .v
-- file.  The simulator looks a module up along the Verilog search path,
-- whose first directory is the one that BSC writes to (-vdir, or else
-- the current directory).
--   * A file there is BSC's own product: it is reused if it is not older
--     than the module's .ba, and regenerated otherwise.
--   * If there is none, a file further along the path is what a link
--     has always used (the directory of the compile, a library, a
--     directory of edited copies that are to replace the generated
--     ones): it is used as found, whatever its age, and nothing is
--     written that would hide it.
--   * A module with no file on the path at all is regenerated.
--   * A module whose file the user names on the command line is the
--     user's to provide (the test is given the base name of the file).
-- The file of a module has the name of the module that writeVerilog
-- calls the main one: the module's own name, or <name>BB for a bit
-- blasted module (see AVerilog), as genFileName shortens it when it is
-- long.
-- Returns
--   * the modules to regenerate
--   * the reused files, by the name that is reported to the user
--   * the files that have to be passed to the simulator.  It finds the
--     file of a module on its search path by the module's name, so only
--     a reused or regenerated file with another name (a shortened or a
--     bit-blasted name) is passed, by its name relative to the current
--     directory.  Passing the others too would collide with a file of
--     the user that defines the same module, and would make the command
--     grow with the design.
--   * an action for the caller to run if regeneration does not complete
--     (a write error, a Verilog filter that fails, an interrupt).  A
--     file that it wrote can then be cut short or unfiltered and still
--     be newer than its .ba, and the next link would reuse it.  The
--     action removes each file of a module to regenerate that has
--     changed since this check; a file that could not be written at
--     all (a read-only one) has not changed, and stays.
partitionStaleVerilogMods :: Flags -> String -> (String -> Bool)
                          -> [(String, ABinModInfo)]
                          -> IO ([(String, ABinModInfo)], [String], [VFileName],
                                 IO ())
partitionStaleVerilogMods flags prefix userProvides abmis = do
    let modName abmi = getIdString (unQualId (apkg_name (abmi_apkg abmi)))
        mainName abmi = if (PPbitBlast `elem` abmi_pps abmi)
                        then modName abmi ++ "BB"
                        else modName abmi
        fileBase = mangleFileName . mainName
        checkOne m@(bafile, abmi) = do
          vName_init <- genFileName mkVName (vdir flags) prefix (mainName abmi)
          let vName = getFullFilePath vName_init
              vNameRel = getRelativeFilePath vName_init
              others = [ dir ++ "/" ++ fileBase abmi ++ "." ++ verSuffix
                       | dir <- drop 1 (vPath flags) ]
              passed = if (fileBase abmi /= modName abmi)
                       then [VFileName vNameRel]
                       else []
          here <- doesFileExist vName
          elsewhere <- if here
                       then return False
                       else fmap or (mapM doesFileExist others)
          fresh <- if here then allFreshVs bafile [vName] else return False
          before <- if here then getModTime vName else return Nothing
          return $ if elsewhere then ([], [], [], [])
                   else if fresh then ([], [vNameRel], passed, [])
                   else ([m], [], passed, [(vName, before)])
    results <- mapM checkOne [ m | m@(_, abmi) <- abmis
                                 , not (userProvides (fileBase abmi)) ]
    let (stales, reused, passed, toWrite) = unzip4 results
        discardOne (name, before) = do
            now <- getModTime name
            when (isJust now && now /= before) $
                removeFile name `catchIOError` (\ _ -> return ())
    return (concat stales, concat reused, concat passed,
            mapM_ discardOne (concat toWrite))

-- The .v file is written before the .ba file, but this can confuse a link
-- with -vdir into treating the .v as stale.  To prevent that, the .v files
-- are touched after the .ba files are written, so that their timestamps
-- are at least as new.
-- (A file that cannot be touched, because a Verilog filter moved it
-- away for example, is left as it is: at worst a link regenerates it.)
touchVFiles :: [VFileName] -> IO ()
touchVFiles = mapM_ touch
  where touch vfn = touchFile (vfnString vfn)
                        `catchIOError` (\ _ -> return ())
