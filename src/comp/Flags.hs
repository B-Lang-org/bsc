module Flags(
             Flags(..),
             FrontEndMode(..),
             storedFlagsPaths,
             redSteps,
             ResourceFlag(..), SATFlag(..), MsgListFlag(..),

             DumpFlag(..),
             hasDump, hasDumpStrict, dumpInfo,

             Verbosity(..), extraVerbose, verbose, quiet,
             moreTalkative, lessTalkative, setVerbose,
        ) where

import Control.Applicative((<|>))
import Data.Maybe(isJust)

import Backend

-- -------------------------
-- Internal flags
--
-- This is the data structure which will be carried through the program.

data Flags = Flags {
        aggImpConds :: Bool,
        allowIncoherentMatches :: Bool,
        backend :: Maybe Backend,
        bdir :: Maybe String,
        biasMethodScheduling :: Bool,
        -- internal: set by the driver when in -c mode (generate a module's
        -- code from its .ba, as a reusable block rather than a runnable top);
        -- never settable from the command line -- see codegenNames
        blockCodegen :: Bool,
        bloogleDb :: Maybe String,
        bluespecDir :: String,
        cIncPath :: [String],
        cLibPath :: [String],
        cLibs :: [String],
        cDebug :: Bool,
        cFlags :: [String],
        cxxFlags :: [String],
        cppFlags :: [String],
        linkFlags :: [String],
        cdir :: Maybe String,
        cpp :: Bool,
        defines :: [String],
        demoteErrors :: MsgListFlag,
        disableAssertions :: Bool,
        passThroughAssertions :: Bool,
        doICheck :: Bool,
        dumpAll :: Maybe (Maybe FilePath), -- maybe dump to file or stdout
        dumps :: [(DumpFlag, Maybe FilePath)], -- dump to file or stdout
        eagerPackUnpack :: Bool,
        enablePoisonPills :: Bool,
        codegenNames :: [String],
        elabOnly :: Bool,
        entry :: Maybe String,
        expandATSlimit :: Int,
        expandIf :: Bool,
        fdir :: Maybe String,
        finalcleanup :: Int,
        genABin :: Bool,
        genName :: [String],
        genSysC :: Bool,
        ifcPathRaw :: [String],
        ifcPath :: [String],
        infoDir :: Maybe String,
        inlineBool :: Bool,
        inlineISyntax :: Bool,
        inlineSimple :: Bool,
        keepAddSize :: Bool,
        keepFires :: Bool,
        keepInlined :: Bool,
        kill :: Maybe (DumpFlag, Maybe String),
        ifLift :: Bool,
        letGen :: Bool,
        liftDicts :: Bool,
        maxTIStackDepth :: Int,
        methodBVI :: Bool,
        methodConf :: Bool,
        methodConditions :: Bool,
        neatNames :: Bool,
        oFile :: String,
        optAggInline :: Bool,
        optATS :: Bool,
        optAndOr :: Bool,
        optBitConst :: Bool,
        optBool :: Bool,
        optFinalPass :: Bool,
        optIfMux :: Bool,
        optIfMuxSize :: Integer,
        optJoinDefs :: Bool,
        optMux :: Bool,
        optMuxExpand :: Bool,
        optMuxConst :: Bool,
        optSched :: Bool,
        optUndet :: Bool,
        parallelSimLink :: Integer,
        patternCheckFuel :: Int,
        printFlags :: Bool,
        printFlagsHidden :: Bool,
        printFlagsRaw :: Bool,
        preprocessOnly :: Bool,
        promoteWarnings :: MsgListFlag,
        readableMux :: Bool,
        redStepsWarnInterval :: Integer,
        redStepsMaxIntervals :: Integer,
        relaxMethodEarliness :: Bool,
        removeEmptyRules :: Bool,
        removeFalseRules :: Bool,
        removeInoutConnect :: Bool,
        removePrimModules :: Bool,
        removeCReg :: Bool,
        removeReg :: Bool,
        removeRWire :: Bool,
        removeCross :: Bool,
        removeStarvedRules :: Bool,
        removeUnusedMods :: Bool,
        removeVerilogDollar :: Bool,
        resetName :: String,
        resource :: ResourceFlag,
        rstGate :: Bool,
        ruleNameCheck :: Bool,
        satBackend :: SATFlag,
        schedConds:: Bool,
        schedDOT :: Bool,
        schedQueries :: [(String,String)],
        showCSyntax :: Bool,
        showCodeGen :: Bool,
        showElabProgress :: Bool,
        showIESyntax :: Bool,
        showISyntax :: Bool,
        showModuleUse :: Bool,
        showRangeConflict :: Bool,
        showSchedule :: Bool,
        showStats :: Bool,
        showUpds :: Bool,
        simplifyCSyntax :: Bool,
        strictMethodSched :: Bool,
        suppressWarnings :: MsgListFlag,
        synthesize :: Bool,
        systemVerilogTasks :: Bool,
        tclShowHidden :: Bool,
        timeStamps :: Bool,
        showVersion :: Bool,
        testAssert :: Bool,
        unsafeAlwaysRdy :: Bool,
        unSpecTo :: String,
        updCheck :: Bool,
        useDPI :: Bool,
        useNegate :: Bool,
        usePrelude :: Bool,
        useProvisoSAT :: Bool,
        stdlibNames :: Bool,
        v95 :: Bool,
        vFlags :: [String],
        vdir :: Maybe String,
        vPathRaw :: [String],
        vPath :: [String],
        vpp :: Bool,
        vsim :: Maybe String,
        verbosity :: Verbosity,
        verilogDeclareAllFirst :: Bool,
        verilogFilter :: [String],
        warnActionShadowing :: Bool,
        warnIncompletePatterns :: Bool,
        warnMethodUrgency :: Bool,
        warnOverlappingPatterns :: Bool,
        warnRedundantProvisos :: Bool,
        warnUndetPred :: Bool,
        -- derive the Verilog "Ports:" comment from the APackage analysis
        -- (getIOPropsA) instead of the netlist measurement; off by default
        -- so the emitted Verilog is unchanged
        semanticPortsComment :: Bool,
        -- build each of a compile's symbol tables from scratch instead
        -- of extending the first (for A/B comparison); not stored in
        -- .ba files, since it changes no output
        rebuildSymTab :: Bool,
        -- last, and not stored in .ba files (GenABin): no .ba is
        -- written in these modes
        frontEndMode :: FrontEndMode
        }
-- don't derive Show -- it causes an optimized ghc build to take a long time
--        deriving (Show)

-- What a source compile produces: everything (the default); only the
-- package's interface, a .bi file written after context reduction
-- (-signature-only); or only the typechecked package, a .btp file
-- (-check-only).  The front-end-only modes read imported packages from
-- .bi files.  -u -check-only gives each package it recompiles a
-- SignatureOnly pass, which writes the .bi and the .bup, and then checks
-- the .bup.
data FrontEndMode = FullCompile | SignatureOnly | CheckOnly
    deriving (Eq, Show)

data Verbosity = Quiet | Normal | Verbose | ExtraVerbose
   deriving(Eq, Show, Ord, Enum)

extraVerbose :: Flags -> Bool
extraVerbose = (== ExtraVerbose) . verbosity

verbose :: Flags -> Bool
verbose = (>= Verbose) . verbosity

setVerbose :: Bool -> Flags -> Flags
setVerbose False f = f
setVerbose True  f = f { verbosity = max Verbose (verbosity f) }

quiet :: Flags -> Bool
quiet = (== Quiet) . verbosity

moreTalkative :: Flags -> Flags
moreTalkative f =
  case verbosity f of
    ExtraVerbose -> f
    v            -> f { verbosity = succ v }

lessTalkative :: Flags -> Flags
lessTalkative f =
  case verbosity f of
    Quiet -> f
    v     -> f { verbosity = pred v }

data DumpFlag
        =
        -- Bluespec source file
          DFdepend
        | DFcpp
        | DFvpp
        | DFbsvlex
        | DFparsed
        | DFimports
        | DFopparse
        | DFsyminitial
        | DFsympostgenwrap
        | DFsympostderiving
        | DFsympostctxreduce
        | DFsympostbinary
        | DFgenfuncwrap
        | DFgenwrap
        | DFderiving
        | DFctxreduce
        | DFconvinst
        | DFtypecheck
        | DFgenforeign
        | DFgenVPI
        | DFsimplified
        | DFliftdicts
        | DFinternal
        | DFbinary
        | DFfixup
        | DFisimpdicts
        | DFisimplify
        | DFwriteBin
        | DFwriteSig
        | DFwriteUntyped
        | DFwriteTyped

        -- module generation
        | DFexpanded
        | DFinlineFmt
        | DFinline
        | DFtransform
        | DFsplitIf
        | DFlift
        | DFiparams
        | DFidroprules
        | DFATS
        | DFATSexpand
        | DFdumpLambdaCalculus
        | DFdumpSAL
        | DFATSperfspec
        | DFATSsplice
        | DFATSclean
        | DFpathsPreSched
        | DFschedule
        | DFresources
        | DFvschedinfo
        | DFscheduledefs
        | DFdumpschedule
        | DFcheckproofs
        | DFpathsPostSched
        | DFnoinline
        | DFaddSchedAssumps
        | DFremoveAssumps
        | DFdropundet
        | DFwriteABin
        | DFwrappergen
        | DFwrappercomp

        -- Wrapper compilation phases
        | DFwrapper_ctxreduce
        | DFwrapper_typecheck
        | DFwrapper_simplified
        | DFwrapper_liftdicts
        | DFwrapper_internal
        | DFwrapper_fixup

        -- Generate Verilog
        | DFforeignMap
        | DFAPackageIOproperties
        | DFastate
        | DFrwire
        | DFcreg
        | DFrenameio
        | DFadropdefs
        | DFaopt
        | DFsynthesize
        | DFveriquirks
        | DFfinalcleanup
        | DFIOproperties
        | DFverilog
        | DFverilogDollar
        | DFwriteVerilog

        -- Link
        | DFreadelab

        -- Link Verilog
        | DFcompileVPI
        | DFveriloglink

        -- Generate/Link Bluesim
        | DFsimExpand
        | DFsimDepend
        | DFsimPackageOpt
        | DFsimMakeCBlocks
        | DFsimCOpt
        | DFsimBlocksToC
        | DFgenSystemC
        | DFwriteC
        | DFbluesimcompile
        | DFbluesimlink

        deriving (Eq, Read, Show, Enum, Bounded)

data ResourceFlag
       = RFoff    -- don't reschedule: fail if not enough resources
       | RFsimple -- reschedule: arbitrate resources (drop first edge in graph)
       deriving (Eq, Show)

data SATFlag
       = SAT_Yices
       | SAT_STP
       deriving (Eq, Show)

data MsgListFlag = AllMsgs | SomeMsgs [String]
                 deriving (Show, Eq)

-----

-- The number of reduction steps is defined based on the interval
redSteps :: Flags -> Integer
redSteps flags = (redStepsWarnInterval flags) *
                 (redStepsMaxIntervals flags)

-----

hasDump :: Flags -> DumpFlag -> Bool
hasDump f d = (isJust $ dumpAll f) || (hasDumpStrict f d)

hasDumpStrict :: Flags -> DumpFlag -> Bool
hasDumpStrict f d = isJust $ lookup d (dumps f)

dumpInfo :: Flags -> DumpFlag -> Maybe (Maybe FilePath)
dumpInfo f d = lookup d (dumps f) <|> dumpAll f

-- -------------------------

-- Only path fields in the .ba copy are relative to the build or installation
-- directory.  Other tools interpret -D, -l, -X and -verilog-filter arguments,
-- so paths embedded in those strings must stay as given.
storedFlagsPaths :: (FilePath -> FilePath) -> Flags -> Flags
storedFlagsPaths r flags =
    let rM = fmap r
        rL = map r
    in  flags {
            bdir = rM (bdir flags),
            bluespecDir = r (bluespecDir flags),
            cIncPath = rL (cIncPath flags),
            cLibPath = rL (cLibPath flags),
            cdir = rM (cdir flags),
            fdir = rM (fdir flags),
            ifcPathRaw = rL (ifcPathRaw flags),
            ifcPath = rL (ifcPath flags),
            infoDir = rM (infoDir flags),
            oFile = r (oFile flags),
            vdir = rM (vdir flags),
            vPathRaw = rL (vPathRaw flags),
            vPath = rL (vPath flags),
            vsim = rM (vsim flags),
            dumps = [ (d, rM mf) | (d, mf) <- dumps flags ],
            dumpAll = fmap rM (dumpAll flags)
        }
