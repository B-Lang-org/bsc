{-# LANGUAGE CPP #-}
module Depend(chkDeps, parseFile, chkParse, doCPP, genDepend, genFileDepend,
              outlaw_sv_kws_as_classic_ids) where

import Data.List(nub)
import Data.Maybe(isNothing)
import Control.Monad(when)
import System.Process(system)
import System.Exit(ExitCode(..))
import System.Directory(getModificationTime, getCurrentDirectory, doesFileExist)
import System.Time -- XXX: in old-time package
import System.IO.Error(ioeGetErrorType)
import GHC.IO.Exception(IOErrorType(..))
import Data.Time.Clock.POSIX(utcTimeToPOSIXSeconds)
import qualified Control.Exception as CE
import qualified Data.Map as DM

import TmpNam(tmpNam, localTmpNam)
import SCC(tsort)
import Flags
import Backend
import Pragma(Pragma(..),PProp(..))
import Position(noPosition, filePosition)
import Error(internalError, EMsg, ErrMsg(..), ErrorHandle, bsError,
             exitFailWith, bsWarning, WMsg)
import PFPrint
import FStringCompat
import Lex
import Parse
import FileNameUtil(hasDotSuf, dropSuf, baseName, dirName,
                    bscSrcSuffix, bsvSrcSuffix, binSuffix,
                    mkAName, mkVName, mkVPIHName, mkVPICName,
                    createEncodedFullFilePath)
import FileIOUtil(readFilesPath, readBinFilePath, readFileCatch, writeFileCatch,
                  removeFileCatch)
import GenBin(currentBinFile, binImports)
import Id
import PreIds(idPrelude, idPreludeBSV)
import Parser.Classic(pPackage, errSyntax, classicWarnings)
import Parser.BSV(bsvParseString)
import CSyntax
import GenFuncWrap(makeGenFuncId)
import IOUtil(getEnvDef, progArgs)
import TopUtils
--import Debug.Trace

outlaw_sv_kws_as_classic_ids :: Bool
outlaw_sv_kws_as_classic_ids = "-outlaw-sv-kws-as-classic-ids" `elem` progArgs

type PkgName = Id
type ModName = Id
type ForeignName = Id

type MClockTime = Maybe ClockTime

-- Compilation status for a package
data CompileStatus = Binary                      -- .bo file, no recompilation needed
                   | UpToDate CPackage [WMsg]    -- parsed source, dependencies up to date
                   | Recompile CPackage [WMsg]   -- parsed source, needs recompilation
                   deriving (Show)

data PkgInfo = PkgInfo {
        pkgName :: PkgName,
        fileName :: FilePath,
        srcMod :: MClockTime,
        lastMod :: MClockTime,
        imports :: [PkgName],
        includes :: [FilePath],
        gens :: [ModName],
        foreigns :: [ForeignName],
        compileStatus :: CompileStatus
        }
    deriving (Show)

getModificationTime' :: FilePath -> IO ClockTime
getModificationTime' file =
  do utcTime <- getModificationTime file
     let (s,frac) = properFraction (utcTimeToPOSIXSeconds utcTime)
     return (TOD s (floor (frac * 10^(12 :: Int))))

-- returns a list of Bluespec source files which need recompiling.
-- (This used to also return a list of all generated files which would
-- result from codegen, so that a later stage could link them.  But this
-- feature is no longer supported.)
chkDeps :: ErrorHandle -> Flags -> String -> IO [(FilePath, CPackage, [WMsg])]
chkDeps errh flags name = do
        let gflags = [ mkId noPosition (mkFString s) | s <- genName flags ]
        (pkg, _, warns) <- parseFile errh flags False name
        let pi = getInfo flags gflags name pkg warns
        (missing, packages) <- transClose (getPkgInfo errh flags CheckImports)
                                  (DM.singleton (pkgName pi) pi) (imports pi)
        when (not (null missing)) $ bsError errh (map missingPackage missing)
        schedulePackages errh flags packages

schedulePackages :: ErrorHandle -> Flags -> DM.Map PkgName PkgInfo ->
                    IO [(FilePath, CPackage, [WMsg])]
schedulePackages errh flags allPackages = do
        -- A binary-only package lists its full transitive closure. Check
        -- every binary's format, but only dependencies with sources can
        -- need rebuilding. Adding ordering constraints between installed
        -- binaries would reorder unrelated source packages.
        let rebuildable p n =
                let dep = allPackages DM.! n
                in case compileStatus dep of
                    Binary -> False
                    -- If a library imports its own caller, leave the
                    -- name clash to BinUtil's S0082 at the import site.
                    _ -> pkgName p `notElem` imports dep
            schedule p = case compileStatus p of
                Binary -> p {imports = filter (rebuildable p) (imports p)}
                _ -> p
            piMap = DM.map schedule allPackages
            pis = DM.elems piMap
        case tsort [ (n, is) | PkgInfo { pkgName = n, imports = is } <- pis ] of
            Left cycle@(firstImport:_) ->
                bsError errh [(getPosition firstImport,
                               ECircularImports (map ppReadable cycle))]
            Right ns -> do
                let lookupPkg n = case DM.lookup n piMap of
                                    Just pi -> pi
                                    Nothing -> internalError "Depend.chkDeps: lookupPkg"
                    -- the pkginfo of all depended modules, in dependency order
                    pis' = map lookupPkg ns
                checked <- chkUpd errh flags DM.empty [] pis'
                return (reverse [(fileName p, pkg, ws) |
                                 p@(PkgInfo {compileStatus = Recompile pkg ws}) <- checked])
            Left [] -> internalError "Depend.chkDeps: tsort empty cycle"

-- Makefile dependencies stop at installed binaries. An incremental
-- build must also check packages reachable only through such a binary.
data PackageSearch = MakefileDeps | CheckImports deriving Eq

missingPackage :: PkgName -> EMsg
missingPackage name = (getIdPosition name, EMissingPackage (pfpString name))

getPkgInfo :: ErrorHandle -> Flags -> PackageSearch -> PkgName -> IO (Maybe PkgInfo)
getPkgInfo errh flags search pname = do
    let file ext = getIdString pname ++ "." ++ ext
        path = ifcPath flags
    src <- readFilesPath errh noPosition False [file bsvSrcSuffix, file bscSrcSuffix] path
    case src of
        Just (_, fname) -> do
            (pkg, _, warns) <- parseFile errh flags True fname
            return (Just (getInfo flags [] fname pkg warns))
        Nothing -> do
            obj <- readBinFilePath errh noPosition False (file binSuffix) path
            let binary (bytes, fname) =
                    PkgInfo { pkgName = pname, fileName = fname,
                              srcMod = Nothing, lastMod = Nothing,
                              imports = if search == CheckImports then binImports bytes else [],
                              includes = [], gens = [], foreigns = [], compileStatus = Binary }
            return (binary <$> obj)

-- Extract PkgInfo from a parsed CPackage
getInfo :: Flags -> [ModName] -> FilePath -> CPackage -> [WMsg] -> PkgInfo
getInfo flags gflags fname pkg@(CPackage i _ imps _ _ defs incs) warns =
    -- include the prelude to avoid failures when predule was updated.
    let prelude
           | not (usePrelude flags) = []
           | i == idPrelude = []
           | i == idPreludeBSV = [idPrelude]
           | otherwise = [idPrelude, idPreludeBSV]
    in PkgInfo { pkgName = i,
                      fileName = fname,
                      srcMod = Nothing,
                      lastMod = Nothing,
                      imports = [ i | CImpId _ i <- imps] ++ prelude,
                      includes = [i |  CInclude i <- incs],
                      gens = [ i | CPragma (Pproperties i pps) <- defs,
                                   PPverilog `elem` pps ] ++
                             [ i | CValueSign (CDef i _ _) <- defs,
                                   i `elem` gflags ] ++
                             [ makeGenFuncId i
                                 | CPragma (Pnoinline is) <- defs,
                                   i <- is ],
                      foreigns = [ i | CPragma (Pproperties _ pps) <- defs,
                                       (PPforeignImport i) <- pps ],
                      compileStatus = UpToDate pkg warns }

-- Visit each package once, but keep every edge. A source may already
-- be known through another branch of a diamond.
transClose :: (PkgName -> IO (Maybe PkgInfo)) -> DM.Map PkgName PkgInfo ->
              [PkgName] -> IO ([PkgName], DM.Map PkgName PkgInfo)
transClose fetch = visit []
  where
    visit missing done [] = return (missing,done)
    visit missing done (n:ns)
      | DM.member n done || n `elem` missing = visit missing done ns
      | otherwise = do
          info <- fetch n
          case info of
            Nothing -> visit (n:missing) done ns
            Just p -> do
                let todo = filter (`DM.notMember` done) (imports p)
                visit missing (DM.insert n p done) (ns ++ todo)

-- This tries to return a list of all files that will be generated from
-- this file after codegen.
-- XXX This needs to be kept in sync with what the backend actually does!
getGenFs :: Flags -> PkgInfo -> [String]
getGenFs flags pi =
    let prefix = dirName (fileName pi) ++ "/"
        getName = getIdString . unQualId
        mkABinFileName i = mkAName (bdir flags) prefix (getName i)
        mkVerFileName i = mkVName (vdir flags) prefix (getName i)
        mkVPIFileNames i = [ mkVPIHName (vdir flags) prefix (getName i),
                             mkVPICName (vdir flags) prefix (getName i) ]
        -- files common to all backends
        foreign_abin_files = map mkABinFileName (foreigns pi)
    in case backend flags of
         Just Bluesim ->
            let mod_abin_files = map mkABinFileName (gens pi)
            in  foreign_abin_files ++ mod_abin_files
         Just Verilog ->
            let mod_ver_files = map mkVerFileName (gens pi)
                foreign_vpi_files = if (useDPI flags)
                                    then []
                                    else concatMap mkVPIFileNames (foreigns pi)
                mod_abin_files =
                    if (genABin flags)
                    then map mkABinFileName (gens pi)
                    else []
            in  foreign_abin_files ++ foreign_vpi_files ++
                mod_ver_files ++ mod_abin_files
         Nothing ->
            foreign_abin_files

depsChanged :: [MClockTime] -> MClockTime -> Bool
depsChanged deps obj = any (\t -> isNothing t || t > obj) deps

-- A package without a synthesis root still supplies a .bo to other
-- packages. Check its format even when no back end has been selected.
checkPackage :: ErrorHandle -> Flags -> [MClockTime] -> PkgInfo -> IO (PkgInfo,Bool)
checkPackage errh flags deps pi = do
    let fname = fileName pi
        bin = putInDir (bdir flags) fname binSuffix
    case compileStatus pi of
      Binary -> do
        valid <- currentBinFile fname
        when (not valid) $ bsError errh [(noPosition, EBinFileVerMismatch fname)]
        tm <- getModTime fname
        return (pi {lastMod = tm}, True)
      Recompile {} -> return (pi,False)
      UpToDate {} -> do
        -- An empty -bdir does not hide a .bo alongside a source file.
        exists <- doesFileExist bin
        let f = if exists then bin else putInDir Nothing fname binSuffix
        src <- getModTime fname
        obj <- getModTime f
        let info = pi {srcMod = src, lastMod = max src obj}
        let stale = isNothing obj || obj < src || depsChanged deps obj
        valid <- if stale then return False else currentBinFile f
        return (info,valid)

-- Track each package once in dependency order. Nothing marks a scheduled
-- rebuild. A binary-only package propagates its dependencies' freshness
-- without being scheduled itself or traversing the closure again.
chkUpd :: ErrorHandle -> Flags -> DM.Map PkgName MClockTime -> [PkgInfo] -> [PkgInfo] -> IO [PkgInfo]
chkUpd errh flags done result [] = return result
chkUpd errh flags done result (entry:pis) = do
    let next p stamp = chkUpd errh flags (DM.insert (pkgName p) stamp done) (p:result) pis
        stamp n = DM.findWithDefault (internalError ("chkUpd " ++ pfpString n)) n done
        deps = map stamp (imports entry)
    (pi,valid) <- checkPackage errh flags deps entry
    case compileStatus pi of
      Binary -> next pi (if any isNothing deps then Nothing else maximum (lastMod pi : deps))
      UpToDate pkg warns | not valid || not (isPreludePkg flags (fileName pi)) -> do
        let genfs = getGenFs flags pi
        genfsClks <- mapM getModTime genfs
        incfsClks <- mapM getModTime (includes pi)
        let needGenUpd = not valid || any (srcMod pi >) genfsClks
            needIncUpd = any (lastMod pi <) incfsClks
            lastCompTime = minimum (lastMod pi : genfsClks)
            needDeps = depsChanged deps lastCompTime
        if needDeps || needGenUpd || needIncUpd then
          next (pi { compileStatus = Recompile pkg warns }) Nothing
        else next pi (lastMod pi)
      _ -> next pi (lastMod pi)

-- Is this an installed library?
isPreludePkg :: Flags -> FilePath -> Bool
isPreludePkg flags n =
    let sl = bluespecDir flags ++ "/Libraries/"
    in  take (length sl) n == sl

getModTime :: String -> IO MClockTime
getModTime f = CE.catch (getModificationTime' f >>= return . Just) handler
  where handler :: CE.SomeException -> IO MClockTime
        handler _ = return Nothing

-----

doCPP :: ErrorHandle -> Flags -> String -> IO String
doCPP errh flags name =
    if cpp flags
    then do
        tempName <- tmpNam
        topNameRoot <- localTmpNam
        let topName = topNameRoot ++ ".c"
            tmpNameOut = tempName ++ ".out"
        writeFileCatch errh topName ("#include \""++name++"\"\n")
        comp <- getEnvDef "CC" dfltCCompile

{- If the compiler specified in the CC environment variable has a
spaces in its name, for example CC="/usr/local/my c compiler/bin/cc",
then this will fail.  You need to properly quote the spaces.  As a
side effect, (and in fact, this was the reason why), if you include
flags in the CC variable, for example CC="cc -g", then it will work.
-}

        let backend_def = case backend flags of
                            Just Bluesim -> ["-D__GENC__"]
                            Just Verilog -> ["-D__GENVERILOG__"]
                            Nothing -> []
            cmd = unwords ([comp] ++ backend_def ++
                           ["-D__BSC__", "-E", "-nostdinc", "-traditional"] ++
                           -- the show function quotes things
                           (map show (cppFlags flags))
                           ++ [ topName, ">", tmpNameOut])
        when (verbose flags) $ putStrLn ("exec: " ++ cmd)
        rc <- system cmd
        case rc of
         ExitSuccess -> do
                file <- readFileCatch errh noPosition tmpNameOut
                removeFileCatch errh topName
                removeFileCatch errh tmpNameOut
                return file
         ExitFailure n -> do
                removeFileCatch errh topName
                removeFileCatch errh tmpNameOut
                exitFailWith errh n
    else readFileCatch errh noPosition name

-- Parse a file: run CPP, dump CPP output, parse, check name, dump CSyntax, stats
-- Returns CPackage, TimeInfo, and warnings for passing to compilation
-- If fatal_name_mismatch is True, package name mismatch causes bsError (aborts)
-- If False, it's just a bsWarning
parseFile :: ErrorHandle -> Flags -> Bool -> FilePath -> IO (CPackage, TimeInfo, [WMsg])
parseFile errh flags fatal_name_mismatch fname = do
    let isClassic = hasDotSuf bscSrcSuffix fname

    t <- getNow
    let dumpnames = (Just (baseName (dropSuf fname)), Nothing, Nothing)

    -- parseSrc needs encoded path for position tracking
    pwd <- getCurrentDirectory
    let fname_encoded = createEncodedFullFilePath fname pwd

    start flags DFcpp
    file <- doCPP errh flags fname_encoded
    _ <- dumpStr errh flags t DFcpp dumpnames file

    -- parseSrc handles its own dump stages (DFparsed, DFvpp, etc.)
    (pkg@(CPackage i _ _ _ _ _ _), t', warns) <- parseSrc isClassic errh flags fname_encoded file

    -- Check for package name mismatch
    let reportMismatch = if fatal_name_mismatch then bsError else bsWarning
    -- Use getIdString rather than pfpString here: pfpString calls isClassic(),
    -- which reads a global IORef.  If it fires before compilePackage calls
    -- setSyntax, GHC can memoize the result as CLASSIC and corrupt the print
    -- mode for the entire subsequent compilation.  Package names are always
    -- simple unqualified identifiers, so getIdString is equivalent.
    when (getIdString i /= baseName (dropSuf fname)) $
         reportMismatch errh
             [(getPosition i, WFilePackageNameMismatch fname (getIdString i))]

    -- dump CSyntax
    when (showCSyntax flags) (putStrLnF (show pkg))
    -- dump stats
    stats flags DFparsed pkg

    return (pkg, t', warns)

-- wrapper to detect file encoding errors (which are detected lazily)
parseSrc :: Bool -> ErrorHandle -> Flags -> String -> String ->
            IO (CPackage, TimeInfo, [WMsg])
parseSrc classic errh flags filename inp = CE.handleJust isEncErr handleErr $ parseSrc' classic errh flags filename inp
    where isEncErr :: CE.IOException -> Maybe CE.IOException
          isEncErr e | InvalidArgument <- ioeGetErrorType e = Just e
                     | otherwise = Nothing
          handleErr _ = bsError errh [(filePosition $ mkFString filename, ENotUTF8)]

parseSrc' :: Bool -> ErrorHandle -> Flags -> String -> String ->
            IO (CPackage, TimeInfo, [WMsg])
parseSrc' True errh flags filename inp = do
  -- Classic parser
  t <- getNow
  let dumpnames = (Just (baseName (dropSuf filename)), Nothing, Nothing)
  start flags DFparsed
  let lflags = LFlags { lf_is_stdlib = stdlibNames flags,
                        lf_allow_sv_kws = not outlaw_sv_kws_as_classic_ids }
  case chkParse pPackage (lexStart lflags (mkFString filename) inp) of
      Right pkg -> do t <- dump errh flags t DFparsed dumpnames pkg
                      let ws = classicWarnings pkg
                      return (pkg, t, ws)
      Left errs -> bsError errh errs
parseSrc' False errh flags filename inp =
  -- BSV parser
  bsvParseString errh flags filename (baseName $ dropSuf filename) inp

chkParse :: Parser [Token] a -> [Token] -> Either [EMsg] a
chkParse p ts =
    case parse p ts of
        Right ((m,_):_) -> Right m
        Left  (ss,ts)   -> Left [errSyntax (filter (not . null ) ss) ts]
        Right []        -> internalError "Depend.chkParse: Right []"

----
findPackages :: ErrorHandle -> Flags -> FilePath -> IO ([EMsg],[PkgInfo])
findPackages errh flags name = do
  let gflags = [ mkId noPosition (mkFString s) | s <- genName flags ]
  (pkg, _, warns) <- parseFile errh flags True name
  let pi = getInfo flags gflags name pkg warns
  (missing, piMap) <- transClose (getPkgInfo errh flags MakefileDeps) (DM.singleton (pkgName pi) pi) (imports pi)
  return (map missingPackage missing, DM.elems piMap)

-- generate the file name dependencies for filename
-- A package depends on its own source file name
-- plus the imported packages (.bo)
-- plus the included files
genDepend :: ErrorHandle -> Flags -> FilePath ->
             IO ([EMsg],[(FilePath, [FilePath])])
genDepend errh flags name = do
  (errs,pis) <- findPackages errh flags name
  let pmap :: DM.Map PkgName PkgInfo
      pmap = DM.fromList [(pkgName pki, pki) | pki <- pis]
      lookupP p =
            case (DM.lookup p pmap) of
              Just pinfo -> [pinfo]
              Nothing    -> [] -- internalError $ "Depend:genDepend " ++ show p
      --
      -- bo name and location
      boName p  = putInDir (bdir flags) (fileName p) binSuffix
      -- bsv source file (if it exists)
      getSelf p | Binary <- compileStatus p = []
                | otherwise = [fileName p]
      --
      getImports p = -- package name .bo
          let fnp p | Binary <- compileStatus p = fileName p
                    | otherwise = boName p
          in map fnp (concatMap lookupP (imports p))
      --
      extr :: PkgInfo -> [(FilePath, [FilePath])]
      extr pki | Binary <- compileStatus pki = []
      extr pki = [(boName pki, getSelf pki ++ getImports pki ++ includes pki)]
  return (errs,concatMap extr pis)

genFileDepend :: ErrorHandle -> Flags -> FilePath -> IO ([EMsg],[FilePath])
genFileDepend errh flags name = do
    (errs,pis) <- findPackages errh flags name
    let extrFiles :: PkgInfo -> [FilePath]
        extrFiles p | Binary <- compileStatus p = []
                    | otherwise = fileName p : includes p
    return (errs, nub $ concatMap extrFiles pis)
