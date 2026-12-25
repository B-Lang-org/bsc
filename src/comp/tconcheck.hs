{-# LANGUAGE CPP #-}
module Main_tconcheck(main) where

-- tconcheck: verify the compiler's handwritten type-constructor constants
-- against the compiled Prelude.
--
-- BSC's front end enforces one type constructor per qualified name, so a
-- qualified Id determines its (kind, sort) payload.  Comparison code relies
-- on this invariant (TyCon/ITCon comparisons are by Id; see CType.hs and
-- IType.hs), and the compiler contains handwritten copies of tycon payloads
-- that could silently drift from the Prelude-derived truth:
--
--   * Type.handwrittenTCons        (src/comp/Type.hs)
--   * ISyntaxUtil.handwrittenITCons (src/comp/ISyntaxUtil.hs)
--   * StdPrel.preTypes and the tyConOf fields of StdPrel.preClasses,
--     which are added to the symbol table through independent paths
--     (MakeSymTab.addTypesUQ / addClassesUQ) with nothing else enforcing
--     agreement.
--
-- This tool obtains a symbol table containing the Prelude the production
-- way -- the same .bo reading (BinUtil.readImports) and symbol-table
-- construction (MakeSymTab.mkSymTab) that bsc itself uses -- and compares
-- every registered constant's kind and sort against it.  It is run during
-- the build, right after the Prelude libraries are compiled, so an edit to
-- the Prelude that changes a payload fails the build instead of silently
-- drifting.
--
-- Exit status 0 iff every entry is OK (or explicitly exempted/waived below).
--
-- "tconcheck -self-test" runs the same checks on constants that are wrong
-- on purpose (see the end of this file) and exits with status 0 iff every
-- one of them is reported.

import Control.Exception(evaluate)
import Control.Monad(forM_)
import Data.List(isPrefixOf)
import qualified Data.Map as M
import System.Environment(getArgs, lookupEnv)
import System.Exit(exitWith, ExitCode(..))
import System.IO

import Error(initErrorHandle)
import Eval(NFData(..))
import Flags(Flags(..))
import FlagsDecode(defaultFlags)
import FStringCompat(mkFString)
import Id
import Position(noPosition)
import PreIds(prelude_id_no, idBit, idInteger, idBool, idFalse, idTrue,
              idAction, idActionValue, idActionValue_,
              idAVValue_, idAVAction_)
import Util(fromJustOrErr)
import PPrint(ppString)
import CSyntax(CPackage(..), CImportedSignature(..), CSignature(..))
import CType(Type(..), TyCon(..), TISort(..), StructSubType(..), Kind(..),
             CTypeclass(..))
import Type(handwrittenTCons, tPrimUnit, tiEnum)
import IType(IType(..), IKind(..))
import ISyntaxUtil(handwrittenITCons)
import IConv(iConvK)
import StdPrel(preTypes, preClasses)
import Pred(Class(..))
import SymTab(SymTab, TypeInfo(..), findType)
import BinUtil(BinMap, readImports, replaceImportedSignatures)
import MakeSymTab(mkSymTab)

-- -------------------------
-- Exemptions and waivers

-- Constants for genuinely internal pseudo-tycons that are never entered in
-- any symbol table.  Missing-from-symtab is otherwise reported as DRIFT.
-- (Currently there are none: every registered constant names a type that
-- the Prelude declares or that StdPrel seeds into the symbol table.)
exemptMissing :: [(Id, String)]
exemptMissing = []

-- Entries confirmed to drift from the Prelude truth, pending direction on
-- the fix.  Waived entries are reported loudly (as DRIFT-WAIVED) but do
-- not fail the check, so that the build can stay green while a fix is
-- decided.  Keep this list EMPTY; do NOT add entries to paper over a
-- check failure.
--
-- (The nine pre-existing drifts this checker originally found -- masked
-- for years by the payload-ignoring TyCon/ITCon comparisons -- were
-- fixed in the commit that emptied this list: Int/UInt/File/ActionValue
-- sorts, ActionValue_ field names, PrimPair's SInterface sort, itInout's
-- kind, itPrimPair's kind via the IKFun fixity declaration, and
-- BufferMode's enum flag.)
knownDrift :: [(String, String)]  -- (section ++ " " ++ name, reason)
knownDrift = []

-- -------------------------
-- Verdicts

data Verdict
    = VOk
    | VExempt String            -- reason
    | VWaived String [String]   -- reason, drift details
    | VDrift [String]           -- drift details

isDrift :: Verdict -> Bool
isDrift (VDrift _) = True
isDrift _ = False

isOk :: Verdict -> Bool
isOk VOk = True
isOk _ = False

-- Apply the knownDrift waiver list
applyWaiver :: String -> String -> Verdict -> Verdict
applyWaiver section name (VDrift details) =
    case lookup (section ++ " " ++ name) knownDrift of
      Just reason -> VWaived reason details
      Nothing -> VDrift details
applyWaiver _ _ v = v

-- -------------------------
-- Comparisons against the symbol table

-- Sort comparison.  Eq on a TISort compares the body of a type synonym
-- with Eq on Type, and that identifies a type constructor by its name (see
-- the Eq and Ord instances of TyCon), so it cannot see a wrong kind or
-- sort written inside the body.  These compare the name, kind and sort of
-- every type constructor.
sameSort :: TISort -> TISort -> Bool
sameSort (TItype n t) (TItype n' t') = n == n' && sameType t t'
sameSort s s' = s == s'

sameType :: Type -> Type -> Bool
sameType (TCon (TyCon i mk s)) (TCon (TyCon i' mk' s')) =
    i == i' && mk == mk' && sameSort s s'
sameType (TAp f a) (TAp f' a') = sameType f f' && sameType a a'
sameType t t' = t == t'

-- Describe a sort difference.  The readable form leaves out some of what
-- is compared (the kinds and sorts inside a synonym body, for one), so
-- when it is the same on both sides the Show form is given instead.
sortDrift :: String -> TISort -> String -> TISort -> [String]
sortDrift lhs s rhs s'
    | sameSort s s' = []
    | otherwise = ["sort: " ++ lhs ++ " = " ++ str s
                   ++ ", " ++ rhs ++ " = " ++ str s']
  where str | ppString s == ppString s' = show
            | otherwise = ppString

-- compare a handwritten (Maybe Kind, TISort) against the symtab payload
checkCT :: SymTab -> Id -> Maybe Kind -> TISort -> Verdict
checkCT symt i mk s =
    case findType symt i of
      Nothing -> missingVerdict i
      Just (TypeInfo _ k _ s' _) ->
          mkVerdict $
              (if mk == Just k then []
               else ["kind: handwritten = " ++ maybe "(none)" ppString mk
                     ++ ", Prelude = " ++ ppString k])
           ++ sortDrift "handwritten" s "Prelude" s'

-- compare a handwritten (IKind, TISort) against the symtab payload,
-- bridging the kind with iConvK (the production Kind -> IKind conversion)
checkIT :: SymTab -> Id -> IKind -> TISort -> Verdict
checkIT symt i ik s =
    case findType symt i of
      Nothing -> missingVerdict i
      Just (TypeInfo _ k _ s' _) ->
          mkVerdict $
              (if iConvK k == ik then []
               else ["kind: handwritten = " ++ ppString ik
                     ++ ", Prelude = " ++ ppString (iConvK k)])
           ++ sortDrift "handwritten" s "Prelude" s'

missingVerdict :: Id -> Verdict
missingVerdict i =
    case lookup i exemptMissing of
      Just why -> VExempt why
      Nothing -> VDrift ["not present in the Prelude symbol table"]

mkVerdict :: [String] -> Verdict
mkVerdict [] = VOk
mkVerdict details = VDrift details

-- -------------------------
-- The four check sections

type Entry = (String, String, Verdict)  -- (section, name, verdict)

-- 1. Type.hs TCon constants vs symtab
checkTCons :: SymTab -> [Type] -> [Entry]
checkTCons symt = map chk
  where
    section = "Type"
    chk (TCon (TyCon i mk s)) =
        (section, getIdString i, checkCT symt i mk s)
    chk t =
        (section, ppString t, VDrift ["registered entry is not a TCon literal"])

-- 2. ISyntaxUtil.hs (and IType.hs) ITCon constants vs symtab
checkITCons :: SymTab -> [IType] -> [Entry]
checkITCons symt = map chk
  where
    section = "ISyntaxUtil"
    chk (ITCon i ik s) =
        (section, getIdString i, checkIT symt i ik s)
    chk t =
        (section, ppString t, VDrift ["registered entry is not an ITCon literal"])

-- 3. StdPrel.preTypes rows vs symtab (these seed the symtab, so this mainly
-- guards against a row being shadowed or dropped on an import path)
checkPreTypes :: SymTab -> [Entry]
checkPreTypes symt = map chk preTypes
  where
    section = "StdPrel.preTypes"
    chk (TypeInfo (Just i) k _ s _) =
        (section, getIdString i, checkCT symt i (Just k) s)
    chk ti =
        (section, ppString ti, VDrift ["preTypes row without a qualified Id"])

-- 4. StdPrel.preClasses: each class's tyConOf payload vs the symtab, and vs
-- its preTypes row (the internal twin pair: MakeSymTab adds preTypes and
-- preClasses through independent paths with nothing enforcing agreement).
-- The tyConOf must name the class itself, and the rows are found by the
-- class name, so a tyConOf taken from another class is reported even
-- though that class's rows agree with it.
checkClasses :: SymTab -> [Class] -> [Entry]
checkClasses symt = concatMap chk
  where
    preTypeMap = M.fromList [ (i, (k, s))
                              | TypeInfo (Just i) k _ s _ <- preTypes ]
    chk cls =
        let CTypeclass ci = name cls
        in  case tyConOf cls of
              TyCon i mk s ->
                  [ ("StdPrel.preClasses(symtab)", getIdString ci,
                     checkName ci i (checkCT symt ci mk s))
                  , ("StdPrel.preClasses(preTypes)", getIdString ci,
                     checkName ci i (checkPair ci mk s))
                  ]
              tc ->
                  [ ("StdPrel.preClasses", getIdString ci,
                     VDrift ["tyConOf is not a TyCon: " ++ ppString tc]) ]
    checkName ci i v
        | i == ci = v
        | otherwise = VDrift ["name: tyConOf = " ++ getIdString i
                              ++ ", class = " ++ getIdString ci]
    checkPair ci mk s =
        case M.lookup ci preTypeMap of
          Nothing -> VDrift ["class has no preTypes row"]
          Just (k, s') ->
              mkVerdict $
                  (if mk == Just k then []
                   else ["kind: tyConOf = " ++ maybe "(none)" ppString mk
                         ++ ", preTypes = " ++ ppString k])
               ++ sortDrift "tyConOf" s "preTypes" s'

-- -------------------------

usage :: IO a
usage = do
    hPutStrLn stderr "Usage: tconcheck [-self-test] [libraries-dir]"
    hPutStrLn stderr "  (default: $BLUESPECDIR/Libraries)"
    exitWith (ExitFailure 2)

main :: IO ()
main = do
    hSetEncoding stdout utf8
    errh <- initErrorHandle
    as <- getArgs
    let (selfTest, as') = case as of
                            ("-self-test" : rest) -> (True, rest)
                            _ -> (False, as)
    libdir <- case as' of
                [] -> do mbsdir <- lookupEnv "BLUESPECDIR"
                         case mbsdir of
                           Just bsdir | not (null bsdir)
                               -> return (bsdir ++ "/Libraries")
                           _ -> do hPutStrLn stderr
                                     "tconcheck: BLUESPECDIR is not set"
                                   usage
                [dir] | not ("-" `isPrefixOf` dir) -> return dir
                _ -> usage
    -- The constants to check are evaluated here, before the Prelude is
    -- read, so that this program holds its own copy of each one before
    -- anything else builds a type constructor with the same name.  (Where
    -- type constructors are shared by name, the first one built for a name
    -- is the one that every later use sees, and a constant evaluated after
    -- the Prelude was read could be handed the Prelude's payload in place
    -- of its own.)
    let (tcons, itcons) | selfTest = (wrongTCons, wrongITCons)
                        | otherwise = (handwrittenTCons, handwrittenITCons)
    evaluate (rnf tcons `seq` rnf itcons)
    -- Read the Prelude the production way: an empty in-memory package gets
    -- the implicit Prelude/PreludeBSV imports (BinUtil.addPrelude), whose
    -- .bo files are read with the production binary reader, and the symbol
    -- table is built by the same MakeSymTab.mkSymTab that bsc invokes.
    let flags = (defaultFlags "") { ifcPath = [libdir] }
        probe = CPackage (mk_homeless_id "TConCheckProbe")
                         (Right []) [] [] [] [] []
    (cpkg@(CPackage _ _ _ impsigs _ _ _), binmap, _)
        <- readImports errh flags (M.empty :: BinMap ()) M.empty probe
    -- Use the full (all-defs) signatures, not just the user-visible ones,
    -- exactly as bsc does when constructing the symbol table for module
    -- generation (see bsc.hs, DFsympostbinary): some checked constants
    -- (e.g. Pred__, SchedPragma) name types that the Prelude declares but
    -- does not export
    let findFn i = fromJustOrErr "tconcheck: binmap" $ M.lookup i binmap
        fullsigs = [ bo_sig
                     | CImpSign _ _ (CSignature si _ _ _) <- impsigs,
                       let (_, _, bo_sig, _, _) = findFn (getIdString si) ]
        cpkgFull = replaceImportedSignatures cpkg fullsigs
    symt <- mkSymTab errh cpkgFull

    if selfTest
      then runSelfTest symt tcons itcons
      else runCheck libdir symt tcons itcons

-- print one line per entry, with the details of anything that is not OK
report :: [Entry] -> IO ()
report entries =
    forM_ entries $ \ (section, nm, verdict) -> do
        let tag = case verdict of
                    VOk -> "OK           "
                    VExempt _ -> "EXEMPT       "
                    VWaived _ _ -> "DRIFT-WAIVED "
                    VDrift _ -> "DRIFT        "
        putStrLn (tag ++ pad 28 section ++ " " ++ nm)
        case verdict of
          VExempt why -> putStrLn ("             " ++ why)
          VWaived why details ->
              mapM_ (putStrLn . ("             " ++)) (why : details)
          VDrift details ->
              mapM_ (putStrLn . ("             " ++)) details
          VOk -> return ()

runCheck :: String -> SymTab -> [Type] -> [IType] -> IO ()
runCheck libdir symt tcons itcons = do
    putStrLn ("tconcheck: checking handwritten tycon constants against "
              ++ libdir)
    let entries = checkTCons symt tcons
               ++ checkITCons symt itcons
               ++ checkPreTypes symt
               ++ checkClasses symt (preClasses symt)
        entries' = [ (sec, nm, applyWaiver sec nm v)
                     | (sec, nm, v) <- entries ]
        results = [ v | (_, _, v) <- entries' ]
    report entries'
    let nOK = length (filter isOk results)
        nDrift = length (filter isDrift results)
        nOther = length results - nOK - nDrift
    if (nDrift == 0)
      then do putStrLn ("tconcheck: " ++ show nOK ++ " entries OK"
                        ++ (if nOther > 0
                            then " (" ++ show nOther ++ " exempt/waived)"
                            else ""))
              exitWith ExitSuccess
      else do putStrLn ("tconcheck: DRIFT in " ++ show nDrift ++ " of "
                        ++ show (length results) ++ " entries")
              exitWith (ExitFailure 1)

pad :: Int -> String -> String
pad n s = s ++ replicate (n - length s) ' '

-- -------------------------
-- Self test

-- Constants that are wrong on purpose.  Each differs from the Prelude in
-- one way that the checks must report.
wrongTCons :: [Type]
wrongTCons =
    [ -- wrong kind
      TCon (TyCon idBit (Just KStar) TIabstract)
      -- wrong sort
    , TCon (TyCon idInteger (Just KStar) (TIstruct SStruct []))
      -- fields in the wrong order
    , TCon (TyCon idActionValue_ (Just (Kfun KStar KStar))
                  (TIstruct SStruct [idAVAction_, idAVValue_]))
      -- constructors in the wrong order
    , TCon (TyCon idBool (Just KStar) (tiEnum [idTrue, idFalse]))
      -- a synonym whose body holds a type constructor with the wrong kind
      -- and sort
    , TCon (TyCon idAction (Just KStar)
                  (TItype 0 (TAp (TCon (TyCon idActionValue (Just KStar)
                                              TIabstract))
                                 tPrimUnit)))
      -- not declared in the Prelude
    , TCon (TyCon (prelude_id_no (mkFString "TConCheckNoSuchType"))
                  (Just KStar) TIabstract)
    ]

wrongITCons :: [IType]
wrongITCons =
    [ -- wrong kind
      ITCon idBit IKStar TIabstract
      -- wrong sort
    , ITCon idInteger IKStar (TIstruct SStruct [])
    ]

-- classes whose tyConOf is another class's: each class is given the
-- tyConOf of the next one
wrongClasses :: SymTab -> [Class]
wrongClasses symt =
    zipWith (\ c c' -> c { tyConOf = tyConOf c' }) cs (drop 1 cs)
  where cs = preClasses symt

-- The comparison rule that makes the check necessary (see the Eq and Ord
-- instances of TyCon): type constructors with the same qualified name are
-- the same whatever their kinds say, and the kinds are compared only when
-- a name is unqualified.
ruleChecks :: [(String, Bool)]
ruleChecks =
    [ ("same qualified name, different kinds: the same",
       q k1 == q k2 && compare (q k1) (q k2) == EQ)
    , ("same qualified name, one kind missing: the same",
       q k1 == q Nothing && compare (q k1) (q Nothing) == EQ)
    , ("same unqualified name, different kinds: different",
       u k1 /= u k2 && compare (u k1) (u k2) /= EQ)
    , ("same name in two packages: different",
       q k1 /= q' k1 && compare (q k1) (q' k1) /= EQ)
    , ("a qualified and an unqualified name, different kinds: different",
       q k1 /= u k2 && compare (q k1) (u k2) /= EQ)
    ]
  where
    k1 = Just KStar
    k2 = Just (Kfun KStar KStar)
    base = mkFString "T"
    q k = TyCon (mkQId noPosition (mkFString "TConCheckA") base) k TIabstract
    q' k = TyCon (mkQId noPosition (mkFString "TConCheckB") base) k TIabstract
    u k = TyCon (mkId noPosition base) k TIabstract

runSelfTest :: SymTab -> [Type] -> [IType] -> IO ()
runSelfTest symt tcons itcons = do
    putStrLn "tconcheck: self test, every entry below must be a DRIFT"
    let entries = checkTCons symt tcons
               ++ checkITCons symt itcons
               ++ checkClasses symt (wrongClasses symt)
        missed = length [ () | (_, _, v) <- entries, not (isDrift v) ]
        broken = [ what | (what, ok) <- ruleChecks, not ok ]
    report entries
    forM_ broken $ \ what -> putStrLn ("RULE BROKEN  " ++ what)
    if (missed == 0 && null broken)
      then do putStrLn ("tconcheck: self test OK, "
                        ++ show (length entries) ++ " wrong entries reported")
              exitWith ExitSuccess
      else do putStrLn ("tconcheck: self test FAILED, "
                        ++ show missed ++ " wrong entries not reported, "
                        ++ show (length broken) ++ " comparison rules broken")
              exitWith (ExitFailure 1)
