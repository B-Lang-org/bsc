-- Pattern-match exhaustiveness and redundancy checking.
--
-- This implements the classic pattern-matrix "usefulness" analysis
-- (Luc Maranget, \"Warnings for pattern matching\", JFP 17(3), 2007),
-- the same foundation used by GHC's -Wincomplete-patterns and
-- -Woverlapping-patterns.
--
-- Literal patterns are rewritten into boolean guards before pattern typing,
-- so each match pairs its source skeleton (from the package the typechecker
-- read) with its typechecked rows.  PatMatchCheck does the pairing after the
-- typecheck barrier; everything here reads only data that barrier forced and
-- symbol-table entries, and builds no Id, FString or type variable.  Prelude
-- names are therefore recognized by spelling (forcing a PreIds constant can
-- intern its string earlier than the compile otherwise would), and types are
-- compared with local helpers that compare generated type variables by
-- number alone.
--
-- Typed Bool guards built from constants, variables, @not@, @&&@ and @||@
-- are lowered to propositional cubes and analyzed with the pattern columns.
-- Unsupported filters and pattern generators remain conservative: they do
-- not contribute to coverage or make later arms redundant.
-- Constructor patterns are resolved against the (resolved) column type using
-- the symbol table, so tagged unions, enums, structs and tuples are all
-- handled.  Column types are only synonym-expanded: a column whose type still
-- holds an associated type function is opaque.  Literal matches over
-- @Bit n@, @UInt n@ and @Int n@ additionally know the finite domain of the
-- type; mixed @Bit@ literals are represented as symbolic cubes, so both
-- enumerated literals and unions of masks can be recognized as exhaustive.
module TCPatCheck(
    PatMatchContext(..),
    PatMatchTypedRow(..),
    PatMatchRow(..),
    PatMatchObligation(..),
    mkClausesObligation,
    completePatMatchObligation,
    isPrelude,
    checkPatMatches
) where

import Data.Bits((.&.), (.|.), xor, complement, bit, testBit, setBit, clearBit,
                 shiftR)
import Data.List(find, findIndex, intercalate, zipWith4)
import Data.Maybe(listToMaybe)
import qualified Data.Map as M
import qualified Data.Set as S

import Classic(isClassic)
import Id
import Position
import Error(WMsg, ErrMsg(..))
import Flags(Flags, patternCheckFuel, warnIncompletePatterns,
             warnOverlappingPatterns)
import CSyntax
import CFreeVars(getPV)
import CType
import Pred(expandSyn, Qual(..))
import qualified Pred(inst)
import Scheme
import Assump
import SymTab
import IntLit
import PFPrint
import PreIds(idPrimPair, idPrimFst, idPrimSnd)
import TCPatCheckTypes
import Util(stableOrdNub)

-- ---------------------------------------------------------------------------
-- Obligations: one source match with its typechecked rows

-- Construct an obligation from the original clauses of a match, or
-- Nothing if the match should not be checked (compiler-generated code,
-- trivially exhaustive single wildcard clauses, malformed arities).
mkClausesObligation :: PatMatchContext -> Position -> Type -> [CClause]
                    -> Maybe PatMatchObligation
mkClausesObligation _ _ _ [] = Nothing
mkClausesObligation ctx pos ty cls@(CClause ps0 _ _ : _)
    -- definitions with compiler-generated names hold compiler-copied
    -- clauses (e.g. a typeclass default replicated into an instance)
    | PMDef i _ <- ctx, isBadId i || isRenamingId i = Nothing
    -- a definition with no patterns has nothing to report examples of
    -- (a guard-only definition can still fail to match, but there is
    -- no pattern to point at)
    | ncols == 0 = Nothing
    | any badArity cls = Nothing
    | any (clauseBindsGeneratedVar) cls = Nothing
    | trivial = Nothing
    | otherwise =
        Just (PatMatchObligation pos' ctx ty ncols (map row cls) Nothing)
  where
    -- point definition warnings at the first clause, not the signature
    pos' = case (ctx, cls) of
             (PMDef _ _, c : _) -> rowPos c
             _ -> pos
    ncols = length ps0
    badArity (CClause ps _ _) = length ps /= ncols
    -- matches in compiler-generated code (deriving, parser desugaring)
    -- bind compiler-generated pattern variables
    clauseBindsGeneratedVar (CClause ps qs _) =
        any isGenVar (S.toList (S.unions (map getPV ps))) ||
        any qualBindsGeneratedVar qs
    qualBindsGeneratedVar (CQGen _ p _) = any isGenVar (S.toList (getPV p))
    qualBindsGeneratedVar (CQFilter _) = False
    isGenVar i = isBadId i || isRenamingId i
    -- a single unguarded clause of variable/wildcard patterns is
    -- trivially exhaustive and trivially irredundant (the common case
    -- for every ordinary definition, so worth filtering early)
    trivial = case cls of
                [CClause ps [] _] -> all isWildPat ps
                _ -> False
    isWildPat (CPVar _) = True
    isWildPat (CPAny _) = True
    isWildPat (CPAs _ p) = isWildPat p
    isWildPat _ = False
    row c@(CClause ps qs _) =
        PatMatchRow { pmr_pos = rowPos c,
                      pmr_sourcePats = ps,
                      pmr_sourceQuals = qs,
                      pmr_typed = Nothing,
                      pmr_gen_dflt = isGenDflt ps }
    rowPos (CClause (p:_) _ _) | getPosition p /= noPosition = getPosition p
    rowPos c = pos
    -- the BSV parser inserts an implicit "default: noop" arm (a CPAny
    -- carrying the case statement's own position) in statement contexts;
    -- deriving uses CPAny at noPosition
    isGenDflt [CPAny p] = p == pos || p == noPosition
    isGenDflt _ = False

-- Attach the typechecked rows to a source obligation.  A mismatch is a
-- shape inconsistency; staying quiet is safer than manufacturing
-- diagnostics from partially paired rows.
completePatMatchObligation :: PatMatchObligation -> [PatMatchTypedRow]
                           -> Maybe PatMatchObligation
completePatMatchObligation o typedRows
    | length (pmo_rows o) /= length typedRows = Nothing
    | otherwise = Just o { pmo_rows = zipWith attach (pmo_rows o) typedRows }
  where
    attach row typed = row { pmr_typed = Just typed }

-- ---------------------------------------------------------------------------
-- Names and types

-- qualEq against the Prelude name with this base spelling
isPrelude :: String -> Id -> Bool
isPrelude s i = getIdBaseString i == s && (null q || q == "Prelude")
  where q = getIdQualString i

-- (==) against the Prelude name with this base spelling
isPreludeExact :: String -> Id -> Bool
isPreludeExact s i = getIdBaseString i == s && getIdQualString i == "Prelude"

-- qualEq against the unqualified tuple field name @_k@ (PreIds.tupleIds)
isTupleField :: Int -> Id -> Bool
isTupleField k i = getIdBaseString i == '_' : show k

-- qualEq against the unqualified tuple pattern constructor (PreIds.idComma)
isCommaId :: Id -> Bool
isCommaId i = getIdBaseString i == ","

-- Structural type equality.  Generated type variables compare by number
-- alone, so their names are never built; type-level strings never compare
-- equal, because their FString may be an unforced thunk.
sameType :: CType -> CType -> Bool
sameType (TVar a) (TVar b) = sameTyVar a b
sameType (TCon a) (TCon b) = sameTyCon a b
sameType (TAp f a) (TAp g b) = sameType f g && sameType a b
sameType (TGen _ n) (TGen _ m) = n == m
sameType _ _ = False

sameTyVar :: TyVar -> TyVar -> Bool
sameTyVar a b
    | isGeneratedTVar a && isGeneratedTVar b = tv_num a == tv_num b
    | not (isGeneratedTVar a) && not (isGeneratedTVar b) =
        tv_num a == tv_num b && tv_name a == tv_name b
    | otherwise = False

sameTyCon :: TyCon -> TyCon -> Bool
sameTyCon (TyStr _ _) _ = False
sameTyCon _ (TyStr _ _) = False
sameTyCon a b = a == b

-- A key with the structure the column-kind cache needs: equal keys give
-- equal column kinds.  A qualified type constructor is identified by name
-- (the one-tycon-per-qualified-name invariant, see Eq TyCon) and whether
-- it arrived as a synonym, which decides whether 'expandSyn' expands it.
-- Types holding a type-level string get no key.
data TyKey = TKVarG Int
           | TKVarU Int Id
           | TKCon Id Bool (Maybe Kind)
           | TKNum Integer
           | TKAp TyKey TyKey
           | TKGen Int
    deriving (Eq, Ord)

tyKey :: CType -> Maybe TyKey
tyKey (TVar v)
    | isGeneratedTVar v = Just (TKVarG (tv_num v))
    | otherwise = Just (TKVarU (tv_num v) (tv_name v))
tyKey (TCon (TyCon i k s)) =
    Just (TKCon i (isSynSort s) (if isUnqualId i then k else Nothing))
  where isSynSort (TItype _ _) = True
        isSynSort _ = False
tyKey (TCon (TyNum n _)) = Just (TKNum n)
tyKey (TCon (TyStr _ _)) = Nothing
tyKey (TAp f a) = TKAp <$> tyKey f <*> tyKey a
tyKey (TGen _ n) = Just (TKGen n)
tyKey (TDefMonad _) = Nothing

-- ---------------------------------------------------------------------------
-- Normalized patterns

-- A constructor (or the single implicit constructor of a struct),
-- resolved against the column type, with instantiated argument types.
data NConDesc = NConDesc {
    nc_typeId :: Id,        -- qualified type id
    nc_name :: Id,          -- constructor name (for witness rendering)
    nc_conNo :: Integer,    -- identity within the type
    nc_isStruct :: Bool,    -- the implicit constructor of a struct
    nc_isEnum :: Bool,      -- member of an enum (no constructor has data)
    nc_argTypes :: [CType], -- instantiated sub-column types
    nc_fieldIds :: [Id],    -- field names (structs); [] for constructors
    -- a Bool constructor that a guard, not a pattern, fixes at its place
    nc_fromGuard :: Bool,
    -- the struct that holds the fields of a constructor declared with
    -- several fields or with named ones
    nc_conFields :: Bool
}

-- Literal domains: Bit n and UInt n have the values [0, 2^n), while Int n
-- has [-2^(n-1), 2^(n-1)-1]; everything else is treated as unbounded.
data LitDomain = LDFinite Integer Integer  -- lo, hi (inclusive)
               | LDInfinite
    deriving (Eq)

-- The widest Bit/UInt/Int type whose values are treated as a finite literal
-- domain.  The finite path reasons with symbolic bit-cubes of the column
-- width, and the cube operations scale with that width.  A wider column is
-- treated as unbounded.  Single values lose nothing by that: they cannot
-- cover such a domain without a wildcard.  Mask patterns do lose something:
-- a few of them can cover a domain of any width, and on a wider column they
-- are not analyzed (see 'bitColumnWidth'), so a match that uses one gets
-- neither warning for that column.
maxFiniteLitWidth :: Integer
maxFiniteLitWidth = 64

data LitKey = LKInt Integer | LKStr String | LKChar Char | LKReal Double
    deriving (Eq, Ord)

-- A symbolic subset of a Bit column.  A set bit in bc_mask fixes the
-- corresponding bit to bc_value; all other bits are unconstrained.
data BitCube = BitCube {
    bc_width :: Integer,
    bc_mask :: Integer,
    bc_value :: Integer
} deriving (Eq, Ord)

data NPat = NWild
          | NCon NConDesc [NPat]
          | NLit LitKey
          | NMask BitCube
          -- The pattern is valid, but its match set is not statically known
          -- (for example, an overloaded StringLiteral conversion).
          | NUnknown

-- What a pattern column looks like, derived from its type
data ColKind = CKData Id [NConDesc]
             | CKStruct NConDesc
             | CKLit LitDomain
             | CKOpaque

-- ---------------------------------------------------------------------------
-- Column type analysis

-- Column types are only synonym-expanded (and their primitive numeric type
-- functions folded): reducing an associated type function needs instance
-- resolution, which draws fresh type variables.  Folding TStrCat would make a
-- new string, so a type that can reach one is left as it is.
normalizeType :: CType -> CType
normalizeType t
    | reachesStrCat t = t
    | otherwise = expandSyn t
  where
    reachesStrCat (TAp f a) = reachesStrCat f || reachesStrCat a
    reachesStrCat (TCon (TyCon i _ srt)) =
        getIdBaseString i == "TStrCat" ||
        case srt of
          TItype _ body -> reachesStrCat body
          _ -> False
    reachesStrCat _ = False

colKind :: SymTab -> CType -> ColKind
colKind r t =
    let t' = normalizeType t
    in  case leftCon t' of
          Nothing -> CKOpaque
          Just tcid
            | isPrelude "Bit" tcid || isPrelude "UInt" tcid ->
                case tyConArgs t' of
                  -- a finite literal domain only up to 'maxFiniteLitWidth'
                  [n] | isTNum n, getTNum n <= maxFiniteLitWidth ->
                    let w = getTNum n
                    in  CKLit (LDFinite 0 (2^w - 1))
                  [n] | isTNum n -> CKLit LDInfinite
                  _ -> CKOpaque
            | isPrelude "Int" tcid ->
                case tyConArgs t' of
                  [n] | isTNum n, getTNum n == 0 ->
                    -- Prelude's inLiteralRange for Int#(0) admits exactly 0.
                    CKLit (LDFinite 0 0)
                  [n] | isTNum n, getTNum n >= 1, getTNum n <= maxFiniteLitWidth ->
                    let w = getTNum n
                    in  CKLit (LDFinite (negate (2^(w-1))) (2^(w-1) - 1))
                  [n] | isTNum n -> CKLit LDInfinite
                  _ -> CKOpaque
            | any (`isPrelude` tcid) ["Integer", "Real", "Char", "String"] ->
                CKLit LDInfinite
            | otherwise ->
                case findType r tcid of
                  Just (TypeInfo (Just qtid) _ _ (TIdata cons is_enum) _) ->
                      case mapM (conDesc r qtid t' is_enum) cons of
                        Just ds | not (null ds) -> CKData qtid ds
                        _ -> CKOpaque
                  Just (TypeInfo (Just qtid) _ _ (TIstruct ss fs) _)
                    | isCheckableStruct ss ->
                      case structDesc r qtid t' (isConFields ss) fs of
                        Just d -> CKStruct d
                        Nothing -> CKOpaque
                  _ -> CKOpaque
  where
    isCheckableStruct SStruct = True
    isCheckableStruct (SDataCon _ _) = True
    -- tuples are the PrimPair interface in the Prelude
    isCheckableStruct (SInterface _) = True
    isCheckableStruct _ = False
    isConFields (SDataCon _ _) = True
    isConFields _ = False

-- Resolve one constructor of a data type at the given (expanded)
-- column type, computing its instantiated payload type.
conDesc :: SymTab -> Id -> CType -> Bool -> Id -> Maybe NConDesc
conDesc r qtid colty is_enum conName = do
    cis <- findCon r conName
    ci <- find (\ ci -> qualEq (ci_id ci) qtid) cis
    let (_ :>: Forall ks (_ :=> cty)) = ci_assump ci
        cti = ci_taginfo ci
    (argty, resty) <- splitArrow1 cty
    tsub <- tgenMatch resty colty
    let vec = instVector ks tsub
    return (NConDesc { nc_typeId = qtid,
                       nc_name = conName,
                       nc_conNo = conNo cti,
                       nc_isStruct = False,
                       nc_isEnum = is_enum,
                       nc_argTypes = [normalizeType (Pred.inst vec argty)],
                       nc_fieldIds = [],
                       nc_fromGuard = False,
                       nc_conFields = False })

-- The single implicit constructor of a struct type, with instantiated
-- field types.
structDesc :: SymTab -> Id -> CType -> Bool -> [Id] -> Maybe NConDesc
structDesc r qtid colty conFields fieldIds = do
    fts <- mapM fieldType fieldIds
    return (NConDesc { nc_typeId = qtid,
                       nc_name = qtid,
                       nc_conNo = 0,
                       nc_isStruct = True,
                       nc_isEnum = False,
                       nc_argTypes = fts,
                       nc_fieldIds = fieldIds,
                       nc_fromGuard = False,
                       nc_conFields = conFields })
  where
    fieldType fid = do
        fis <- findField r fid
        fi <- find (\ fi -> qualEq (fi_id fi) qtid) fis
        let (_ :>: Forall ks (_ :=> fty)) = fi_assump fi
        (sty, resty) <- splitArrow1 fty
        tsub <- tgenMatch sty colty
        let vec = instVector ks tsub
        return (normalizeType (Pred.inst vec resty))

-- Instantiate the variables fixed by the result/containing struct, while
-- leaving field-local quantified variables recognizable as opaque TGen nodes.
-- Requiring every quantified variable to occur in the result used to make one
-- higher-rank field discard the entire enclosing constructor.
instVector :: [Kind] -> M.Map Int Type -> [Type]
instVector ks tsub =
    [ M.findWithDefault (TGen noPosition n) n tsub
    | n <- [0 .. length ks - 1] ]

-- Split exactly one (the outermost) arrow of a type.
splitArrow1 :: Type -> Maybe (Type, Type)
splitArrow1 (TAp (TAp (TCon arr@(TyCon _ _ _)) a) rt)
    | isTConArrow arr = Just (a, rt)
splitArrow1 _ = Nothing

-- Match a scheme body type (containing TGen) against a concrete type,
-- returning the TGen instantiation.
tgenMatch :: Type -> Type -> Maybe (M.Map Int Type)
tgenMatch (TGen _ n) t = Just (M.singleton n t)
tgenMatch (TAp f a) (TAp f' a') = do
    m1 <- tgenMatch f f'
    m2 <- tgenMatch a a'
    mergeMatch m1 m2
tgenMatch (TCon c) (TCon c') | sameTyCon c c' = Just M.empty
tgenMatch (TVar v) (TVar v') | sameTyVar v v' = Just M.empty
tgenMatch _ _ = Nothing

mergeMatch :: M.Map Int Type -> M.Map Int Type -> Maybe (M.Map Int Type)
mergeMatch m1 m2 =
    let both = M.intersectionWith sameType m1 m2
    in  if and (M.elems both) then Just (M.union m1 m2) else Nothing

-- ---------------------------------------------------------------------------
-- Pattern normalization

-- Normalizing a literal yields Nothing only for an impossible/inconsistent
-- shape, such as a literal outside the finite target domain.  Valid patterns
-- whose match set is not statically knowable become NUnknown, so they
-- suppress conclusions only locally instead of abandoning unrelated
-- constructor diagnostics.  Every other pattern is normalized through its
-- typed form ('buildCoveragePat').
normLitPat :: SymTab -> CType -> CPat -> Maybe NPat
normLitPat r t p =
    case p of
      CPMixedLit _ base chunks ->
          case bitColumnWidth t of
            Just width -> NMask <$> mixedLitCube width base chunks
            Nothing -> Just NUnknown
      CPLit (CLiteral _ l) -> normLit Just l
      CPNegLit (CLiteral _ l) -> normLit negateLitKey l
      _ -> Just NUnknown
  where
    -- 'signed' gives the literal's value the sign of its pattern
    normLit signed l =
          case colKind r t of
            CKLit dom -> do
                sourceKey <- litKey l >>= signed
                let sizedWidth = sizedLitWidth l
                key <- case (sourceKey, sizedWidth) of
                         (LKInt v, Nothing) | v < 0 -> negLitKey t v
                         _ -> Just sourceKey
                case canonicalLitKey t sizedWidth key of
                  Nothing -> Just NUnknown
                  Just k ->
                    -- a literal outside the column's finite domain (a
                    -- typecheck-time literal is only range-checked at
                    -- elaboration) would break completeness analysis
                    case (k, dom) of
                      (LKInt v, LDFinite lo hi) | v < lo || v > hi -> Nothing
                      _ -> Just (NLit k)
            _ -> Just NUnknown

-- ---------------------------------------------------------------------------
-- Pairing source patterns with their typed forms

-- Build a constructor descriptor from the exact constructor instance emitted
-- by pattern typing.  Unlike 'conDesc', this does not recover instantiations by
-- matching a scheme result against the column type: CPConTs already records
-- the instantiation vector chosen by the typechecker.
typedCoverageCon :: SymTab -> Id -> Id -> [CType]
                 -> Maybe CoverageCon
typedCoverageCon r typeId conId instTypes = do
    cis <- findCon r conId
    ci <- find (\ x -> qualEq (ci_id x) typeId) cis
    let (cname :>: Forall ks (_ :=> cty)) = ci_assump ci
    if length ks /= length instTypes
      then Nothing
      else do
        (argty, _) <- splitArrow1 (Pred.inst instTypes cty)
        let qtid = ci_id ci
            isEnum = case findType r qtid of
                       Just (TypeInfo _ _ _ (TIdata _ b) _) -> b
                       _ -> False
        return CoverageCon {
            cc_typeId = qtid,
            cc_name = cname,
            cc_conNo = conNo (ci_taginfo ci),
            cc_isStruct = False,
            cc_isEnum = isEnum,
            cc_argTypes = [normalizeType argty],
            cc_fieldIds = [] }

coverageStructCon :: NConDesc -> CoverageCon
coverageStructCon sd = CoverageCon {
    cc_typeId = nc_typeId sd,
    cc_name = nc_name sd,
    cc_conNo = nc_conNo sd,
    cc_isStruct = True,
    cc_isEnum = False,
    cc_argTypes = nc_argTypes sd,
    cc_fieldIds = nc_fieldIds sd }

-- Pair one untouched source pattern with the pattern emitted by TCPat.  The
-- result is total: a mismatch becomes a local opaque node, preserving useful
-- facts in the enclosing constructor rather than abandoning the whole match.
buildCoveragePat :: SymTab -> CoveragePlace -> CType
                 -> CPat -> CPat -> (CoveragePat, [CoverageBinder])
buildCoveragePat r place ty source typed =
    case source of
      CPVar i ->
          (CoverageWild pos place nty, [CoverageBinder i place nty])
      CPAny _ -> (CoverageWild pos place nty, [])
      CPAs i p ->
          case typed of
            CPAs _ p' ->
                let (cp, bs) = buildCoveragePat r place nty p p'
                in  (cp, CoverageBinder i place nty : bs)
            _ -> (CoverageOpaque pos place nty, [CoverageBinder i place nty])
      CPLit l -> (CoverageLitPat pos place nty (CoveragePositive l), [])
      CPNegLit l ->
          (CoverageLitPat pos place nty (CoverageNegative l), [])
      CPMixedLit p base chunks ->
          (CoverageMaskPat p place nty base chunks, [])
      CPCon c [p1, p2] | isCommaId c ->
          -- TCPat types a tuple pattern as a PrimPair struct pattern
          case typed of
            CPstruct _ _ typedFields@[_, _] ->
                buildCoverageStruct r place nty pos
                    (zip (map fst typedFields) [p1, p2]) typedFields
            _ -> opaque
      CPCon _ ps -> buildCoverageConstructor ps
      CPCon1 _ _ p -> buildCoverageConstructor [p]
      CPstruct _ _ fields ->
          case typed of
            CPstruct _ _ typedFields ->
                buildCoverageStruct r place nty pos fields typedFields
            CPConTs ti ci instTypes [typedPayload] ->
                -- Constructor-with-named-fields syntax: the source struct is
                -- the constructor payload, not the outer tagged-union node.
                buildOuterConstructor ti ci instTypes source typedPayload
            _ -> opaque
      _ -> opaque
  where
    pos = getPosition source
    nty = normalizeType ty
    opaque = (CoverageOpaque pos place nty, [])

    buildCoverageConstructor sourceArgs =
        case typed of
          CPConTs ti ci instTypes [typedPayload]
            | Just sourcePayload <- sourcePayloadFor sourceArgs typedPayload ->
              buildOuterConstructor ti ci instTypes sourcePayload typedPayload
          _ -> opaque

    -- The source arguments in the form TCPat.tiPCon typed them: one
    -- argument is the payload itself, and none or several become a unit or
    -- anonymous-field struct.  That struct's Ids are the typed payload's,
    -- since 'buildCoverageStruct' pairs fields by position.
    sourcePayloadFor [p] _ = Just p
    sourcePayloadFor ps (CPstruct mb i typedFields)
      | length ps == length typedFields =
          Just (CPstruct mb i (zip (map fst typedFields) ps))
    sourcePayloadFor _ _ = Nothing

    buildOuterConstructor ti ci instTypes sourcePayload typedPayload =
        case typedCoverageCon r ti ci instTypes of
          Just cc | [payloadTy] <- cc_argTypes cc ->
            let payloadPlace = projectCoveragePlace place
                                   (CoverageConArg (cc_name cc) 0)
                (payload, bs) = buildCoveragePat r payloadPlace
                                                 payloadTy sourcePayload
                                                 typedPayload
            in  (CoverageConPat pos place nty cc [payload], bs)
          _ -> opaque

-- Pair the explicitly mentioned fields by their resolved typed Id, and
-- synthesize wildcards for omitted fields.
buildCoverageStruct :: SymTab -> CoveragePlace -> CType -> Position
                    -> [(Id, CPat)] -> [(Id, CPat)]
                    -> (CoveragePat, [CoverageBinder])
buildCoverageStruct r place ty pos sourceFields typedFields =
    case colKind r ty of
      CKStruct sd | length sourceFields == length typedFields ->
          let cc = coverageStructCon sd
              supplied = zipWith pairField sourceFields typedFields
              children = map (buildField supplied)
                             (zip (nc_fieldIds sd) (nc_argTypes sd))
              (ps, bss) = unzip children
          in  (CoverageConPat pos place ty cc ps, concat bss)
      _ -> (CoverageOpaque pos place ty, [])
  where
    pairField (_, sourcePat) (typedId, typedPat) =
        (typedId, sourcePat, typedPat)
    sameField f1 f2 = getIdBase f1 == getIdBase f2
    buildField supplied (fieldId, fieldTy) =
        let fieldPlace = projectCoveragePlace place (CoverageField fieldId)
        in  case find (\ (typedId, _, _) -> sameField typedId fieldId)
                      supplied of
              Just (_, sourcePat, typedPat) ->
                  buildCoveragePat r fieldPlace fieldTy
                                   sourcePat typedPat
              Nothing ->
                  (CoverageWild noPosition fieldPlace fieldTy, [])

coverageNConDesc :: CoverageCon -> NConDesc
coverageNConDesc cc = NConDesc {
    nc_typeId = cc_typeId cc,
    nc_name = cc_name cc,
    nc_conNo = cc_conNo cc,
    nc_isStruct = cc_isStruct cc,
    nc_isEnum = cc_isEnum cc,
    nc_argTypes = cc_argTypes cc,
    nc_fieldIds = cc_fieldIds cc,
    nc_fromGuard = False,
    nc_conFields = False }

normCoveragePat :: SymTab -> CoveragePat -> Maybe NPat
normCoveragePat r cp =
    case cp of
      CoverageWild {} -> Just NWild
      CoverageOpaque {} -> Just NUnknown
      CoverageConPat _ _ _ cc ps ->
          NCon (coverageNConDesc cc) <$> mapM (normCoveragePat r) ps
      CoverageLitPat _ _ t (CoveragePositive l) ->
          normLitPat r t (CPLit l)
      CoverageLitPat _ _ t (CoverageNegative l) ->
          normLitPat r t (CPNegLit l)
      CoverageMaskPat p _ t base chunks ->
          normLitPat r t (CPMixedLit p base chunks)

-- ---------------------------------------------------------------------------
-- Typed guard formulas

guardAnd :: CoverageGuard -> CoverageGuard -> CoverageGuard
guardAnd CoverageGuardFalse _ = CoverageGuardFalse
guardAnd _ CoverageGuardFalse = CoverageGuardFalse
guardAnd CoverageGuardTrue b = b
guardAnd a CoverageGuardTrue = a
guardAnd CoverageGuardUnknown _ = CoverageGuardUnknown
guardAnd _ CoverageGuardUnknown = CoverageGuardUnknown
guardAnd a b | a == b = a
guardAnd a b = CoverageGuardAnd a b

guardOr :: CoverageGuard -> CoverageGuard -> CoverageGuard
guardOr CoverageGuardTrue _ = CoverageGuardTrue
guardOr _ CoverageGuardTrue = CoverageGuardTrue
guardOr CoverageGuardFalse b = b
guardOr a CoverageGuardFalse = a
guardOr CoverageGuardUnknown _ = CoverageGuardUnknown
guardOr _ CoverageGuardUnknown = CoverageGuardUnknown
guardOr a b | a == b = a
guardOr a b = CoverageGuardOr a b

guardNot :: CoverageGuard -> CoverageGuard
guardNot CoverageGuardTrue = CoverageGuardFalse
guardNot CoverageGuardFalse = CoverageGuardTrue
guardNot CoverageGuardUnknown = CoverageGuardUnknown
guardNot (CoverageGuardNot g) = g
guardNot g = CoverageGuardNot g

-- 'rowVars' holds every variable that the row's patterns bind, including
-- those bound inside a pattern that 'buildCoveragePat' left opaque.
-- 'scrutVar' is the matched expression of a one-column case when that is a
-- plain Bool variable.
buildCoverageGuard :: S.Set Id -> Maybe Id -> [CoverageBinder] -> [CQual]
                   -> [[CQual]] -> CoverageGuard
buildCoverageGuard rowVars scrutVar binders sourceQuals typedGroups
    | length sourceQuals /= length typedGroups = CoverageGuardUnknown
    | otherwise = foldl guardAnd CoverageGuardTrue
                        (zipWith guardQual sourceQuals typedGroups)
  where
    binderMap = M.fromList [(cb_id b, b) | b <- binders]

    guardQual (CQFilter _) [CQFilter e] = guardExpr e
    -- A generator can fail and brings new binders into scope.  Until the
    -- coverage IR has a term/pattern-guard oracle, keep the whole row opaque.
    guardQual (CQGen {}) _ = CoverageGuardUnknown
    guardQual _ _ = CoverageGuardUnknown

    guardExpr (CHasType e _) = guardExpr e
    guardExpr (CConT ti ci _) | Just g <- boolConst ti ci = g
    guardExpr (CCon0 (Just ti) ci) | Just g <- boolConst ti ci = g
    guardExpr (CVar i) =
      case M.lookup i binderMap of
        Just b | isBoolType (cb_type b) ->
          CoverageGuardAtom (CoveragePatternPlace (cb_place b))
        Just _ -> CoverageGuardUnknown
        -- The row binds this variable at a place that was not recorded (it
        -- is inside an opaque pattern), so its value is part of the matched
        -- value and is not a condition shared with the other rows.
        Nothing | i `S.member` rowVars -> CoverageGuardUnknown
        -- The guard tests the matched value itself, not a second variable.
        Nothing | scrutVar == Just i ->
          CoverageGuardAtom (CoveragePatternPlace (rootCoveragePlace 0))
        -- The enclosing typed filter (or one of the exact Prelude Boolean
        -- operators recognized below) establishes that this leaf is Bool.
        -- Its resolved Id is stable across rows in this obligation.
        Nothing -> CoverageGuardAtom (CoverageFreeVariable i)
    guardExpr (CApply (CVar i) [e])
      | isPreludeExact "not" i = guardNot (guardExpr e)
    guardExpr (CApply (CVar i) [e1, e2])
      | isPreludeExact "&&" i = guardAnd (guardExpr e1) (guardExpr e2)
      | isPreludeExact "||" i = guardOr (guardExpr e1) (guardExpr e2)
    -- Accept the curried form defensively; current typed dumps use the
    -- multi-argument form above.
    guardExpr (CApply (CApply (CVar i) [e1]) [e2])
      | isPreludeExact "&&" i = guardAnd (guardExpr e1) (guardExpr e2)
      | isPreludeExact "||" i = guardOr (guardExpr e1) (guardExpr e2)
    guardExpr (CBinOp e1 i e2)
      | isPreludeExact "&&" i = guardAnd (guardExpr e1) (guardExpr e2)
      | isPreludeExact "||" i = guardOr (guardExpr e1) (guardExpr e2)
    guardExpr _ = CoverageGuardUnknown

    boolConst ti ci
      | not (isPreludeExact "Bool" ti) = Nothing
      | isPreludeExact "True" ci = Just CoverageGuardTrue
      | isPreludeExact "False" ci = Just CoverageGuardFalse
      | otherwise = Nothing

isBoolType :: CType -> Bool
isBoolType t =
    case leftCon (normalizeType t) of
      Just i -> isPreludeExact "Bool" i
      Nothing -> False

type GuardCube = M.Map CoverageGuardAtom Bool

guardFormulaAtoms :: CoverageGuard -> S.Set CoverageGuardAtom
guardFormulaAtoms CoverageGuardTrue = S.empty
guardFormulaAtoms CoverageGuardFalse = S.empty
guardFormulaAtoms (CoverageGuardAtom a) = S.singleton a
guardFormulaAtoms (CoverageGuardNot g) = guardFormulaAtoms g
guardFormulaAtoms (CoverageGuardAnd a b) =
    S.union (guardFormulaAtoms a) (guardFormulaAtoms b)
guardFormulaAtoms (CoverageGuardOr a b) =
    S.union (guardFormulaAtoms a) (guardFormulaAtoms b)
guardFormulaAtoms CoverageGuardUnknown = S.empty

-- Convert a supported formula to a reduced union of Boolean cubes.  The Bool
-- parameter is the desired polarity, which pushes negation inward without an
-- intermediate formula.  Every syntax node and cartesian-product pair is
-- charged to the same user-configurable fuel as the matrix analysis.
guardCubes :: Fuel -> CoverageGuard -> (Fuel, Maybe [GuardCube])
guardCubes fuel CoverageGuardUnknown = (fuel, Nothing)
guardCubes fuel g = dnf fuel True g
  where
    dnf f _ _ | f <= 0 = (f, Nothing)
    dnf f polarity formula =
      let f' = f - 1
      in case formula of
           CoverageGuardTrue ->
             (f', Just (if polarity then [M.empty] else []))
           CoverageGuardFalse ->
             (f', Just (if polarity then [] else [M.empty]))
           CoverageGuardAtom a ->
             (f', Just [M.singleton a polarity])
           CoverageGuardNot x -> dnf f' (not polarity) x
           CoverageGuardAnd a b
             | polarity -> productDNF f' a True b True
             | otherwise -> unionDNF f' a False b False
           CoverageGuardOr a b
             | polarity -> unionDNF f' a True b True
             | otherwise -> productDNF f' a False b False
           CoverageGuardUnknown -> (f', Nothing)

    unionDNF f a pa b pb =
      case dnf f pa a of
        (f1, Nothing) -> (f1, Nothing)
        (f1, Just as) ->
          case dnf f1 pb b of
            (f2, Nothing) -> (f2, Nothing)
            (f2, Just bs) -> reduceCubes f2 (as ++ bs)

    productDNF f a pa b pb =
      case dnf f pa a of
        (f1, Nothing) -> (f1, Nothing)
        (f1, Just as) ->
          case dnf f1 pb b of
            (f2, Nothing) -> (f2, Nothing)
            (f2, Just bs) ->
              case cross f2 as bs [] of
                (f3, Nothing) -> (f3, Nothing)
                (f3, Just cs) -> reduceCubes f3 cs

    cross f [] _ acc = (f, Just (reverse acc))
    cross f _ _ _ | f <= 0 = (f, Nothing)
    cross f (a:as) bs acc =
      case crossOne f a bs acc of
        (f1, Nothing) -> (f1, Nothing)
        (f1, Just acc') -> cross f1 as bs acc'

    crossOne f _ [] acc = (f, Just acc)
    crossOne f _ _ _ | f <= 0 = (f, Nothing)
    crossOne f a (b:bs) acc =
      case mergeCube f a b of
        (f', Nothing) -> (f', Nothing)
        (f', Just Nothing) -> crossOne f' a bs acc
        (f', Just (Just c)) -> crossOne f' a bs (c : acc)

-- The outer Maybe reports fuel exhaustion; the inner Maybe reports two
-- incompatible cubes.  Iterate over the smaller map, charging the pair and
-- every lookup/insertion, so growing conjunctions cannot hide quadratic work
-- behind a single charge per cartesian-product pair.
mergeCube :: Fuel -> GuardCube -> GuardCube
          -> (Fuel, Maybe (Maybe GuardCube))
mergeCube fuel _ _ | fuel <= 0 = (fuel, Nothing)
mergeCube fuel a b = mergeAtoms (fuel - 1) (M.toList smaller) larger
  where
    (smaller, larger)
      | M.size a <= M.size b = (a, b)
      | otherwise = (b, a)

    mergeAtoms f [] merged = (f, Just (Just merged))
    mergeAtoms f _ _ | f <= 0 = (f, Nothing)
    mergeAtoms f ((atom, value):atoms) merged =
      let f' = f - 1
      in case M.lookup atom merged of
           Just value' | value /= value' -> (f', Just Nothing)
           Just _ -> mergeAtoms f' atoms merged
           Nothing -> mergeAtoms f' atoms (M.insert atom value merged)

-- Reduce a union of cubes incrementally.  Besides charging each input cube,
-- every subsumption comparison and every atom lookup consumes fuel.  This is
-- important because repeated reduction of a growing disjunction is otherwise
-- quadratic (or worse across a nested formula) despite a small syntax tree.
reduceCubes :: Fuel -> [GuardCube] -> (Fuel, Maybe [GuardCube])
reduceCubes fuel cubes = go fuel [] cubes
  where
    go f acc [] = (f, Just acc)
    go f _ _ | f <= 0 = (f, Nothing)
    go f acc (cube:cubes') =
      case insertCube (f - 1) cube acc [] of
        (f', Nothing) -> (f', Nothing)
        (f', Just acc') -> go f' acc' cubes'

    -- The cubes in @kept@ precede those still in @rest@.  If an existing
    -- cube subsumes the candidate, cubes already removed by the candidate
    -- are also subsumed by that existing cube (by transitivity), so the
    -- partial filtering remains valid.
    insertCube f cube [] kept = (f, Just (reverse kept ++ [cube]))
    insertCube f _ _ _ | f <= 0 = (f, Nothing)
    insertCube f cube rest@(existing:existing') kept =
      case cubeSubsumes f existing cube of
        (f1, Nothing) -> (f1, Nothing)
        (f1, Just True) -> (f1, Just (reverse kept ++ rest))
        (f1, Just False) ->
          case cubeSubsumes f1 cube existing of
            (f2, Nothing) -> (f2, Nothing)
            (f2, Just True) -> insertCube f2 cube existing' kept
            (f2, Just False) ->
              insertCube f2 cube existing' (existing:kept)

    cubeSubsumes f _ _ | f <= 0 = (f, Nothing)
    cubeSubsumes f general specific =
      checkAtoms (f - 1) (M.toList general)
      where
        checkAtoms f' [] = (f', Just True)
        checkAtoms f' _ | f' <= 0 = (f', Nothing)
        checkAtoms f' ((atom, value):atoms) =
          let f'' = f' - 1
          in if M.lookup atom specific == Just value
             then checkAtoms f'' atoms
             else (f'', Just False)

guardCubePats :: [CoverageGuardAtom] -> GuardCube -> [NPat]
guardCubePats atoms cube = map atAtom atoms
  where
    atAtom a = case M.lookup a cube of
                 Nothing -> NWild
                 Just False -> NLit (LKInt 0)
                 Just True -> NLit (LKInt 1)

-- A guard atom that denotes a pattern place is not independent of the
-- patterns: it IS the value at that place.  Modeling it as an extra matrix
-- column would let the analysis assign the atom and the place's pattern
-- inconsistently and report impossible uncovered witnesses.  Instead, each
-- cube's pattern-place assignments are folded into the row's own pattern
-- vector, so the guard constrains the same column the patterns constrain.
-- Only free-variable atoms become extra (shared) Bit#(1) columns.

-- The Bool constructors, resolved at the type of a Bool-typed binder of
-- the row (every pattern-place atom is one); Nothing if it has none.
boolCons :: SymTab -> [CoverageBinder] -> Maybe [NConDesc]
boolCons r binders =
    listToMaybe [ cds | b <- binders, isBoolType (cb_type b),
                        CKData _ cds <- [colKind r (cb_type b)] ]

boolConName :: Bool -> String
boolConName v = if v then "True" else "False"

-- The Bool constructor matched when the atom has the given value.
boolConDesc :: Maybe [NConDesc] -> Bool -> Maybe NConDesc
boolConDesc bools v = do
    cds <- bools
    find (\ cd -> isPrelude (boolConName v) (nc_name cd)) cds

-- Constrain the pattern vector at a place to a Boolean value.
-- @Nothing@: the place cannot be navigated (e.g. it is inside an opaque
-- node), so the enclosing guard must be treated as unknown; this is
-- independent of the value, letting callers pre-check with either one.
-- @Just Nothing@: the assignment contradicts the pattern (an empty match
-- set).  @Just (Just ps)@: the constrained vector.
foldPlaceAtom :: Maybe [NConDesc] -> [NPat] -> CoveragePlace -> Bool
              -> Maybe (Maybe [NPat])
foldPlaceAtom bools ps0 (CoveragePlace col projs) v = atCol col ps0
  where
    atCol _ [] = Nothing
    atCol 0 (p : rest) = fmap (fmap (: rest)) (atPat projs p)
    atCol n (p : rest) = fmap (fmap (p :)) (atCol (n - 1) rest)

    atPat [] p = leaf p
    atPat (proj : rest) (NCon cd args) = do
        n <- projIndex cd proj
        arg <- indexMaybe args n
        let rewrap arg' = NCon cd (take n args ++ arg' : drop (n + 1) args)
        fmap (fmap rewrap) (atPat rest arg)
    atPat _ _ = Nothing

    projIndex cd (CoverageConArg cn n) | nc_name cd `qualEq` cn = Just n
    projIndex cd (CoverageField f) =
        findIndex (\ fid -> getIdBase fid == getIdBase f) (nc_fieldIds cd)
    projIndex _ _ = Nothing

    indexMaybe xs n | n >= 0, (x : _) <- drop n xs = Just x
                    | otherwise = Nothing

    -- The binder was typed Bool (buildCoverageGuard checks), so the leaf
    -- is a wildcard or a Bool constructor pattern (via an as-pattern).
    leaf NWild = do
        cd <- boolConDesc bools v
        Just (Just (NCon (cd { nc_fromGuard = True }) [NWild]))
    leaf p@(NCon cd _)
      | isPrelude "Bool" (nc_typeId cd) =
          if isPrelude (boolConName v) (nc_name cd)
          then Just (Just p)
          else Just Nothing
    leaf _ = Nothing

-- Mixed literals are implemented by rmPatLit as equality tests on their known
-- bit slices.  The rightmost source chunk is at bit zero; wildcard chunks and
-- bits above the textual literal impose no constraint.
mixedLitCube :: Integer -> Integer -> [(Integer, Maybe Integer)]
             -> Maybe BitCube
mixedLitCube colWidth base chunks = do
    bitsPerDigit <- case base of
                      2 -> Just 1
                      8 -> Just 3
                      16 -> Just 4
                      _ -> Nothing
    (textWidth, mask, value) <- foldr (addChunk bitsPerDigit)
                                     (Just (0, 0, 0)) chunks
    if textWidth <= colWidth
       then Just (BitCube colWidth mask value)
       else Nothing
  where
    addChunk bitsPerDigit (len, mbValue) acc = do
        (offset, mask, value) <- acc
        if len < 0 then Nothing else do
          let width = len * bitsPerDigit
              chunkMask = lowMask width
          case mbValue of
            Nothing -> Just (offset + width, mask, value)
            Just v | v >= 0 && v <= chunkMask ->
              Just (offset + width,
                    mask .|. (chunkMask * 2^offset),
                    value .|. (v * 2^offset))
            _ -> Nothing

bitColumnWidth :: CType -> Maybe Integer
bitColumnWidth t =
    case normalizeType t of
      t' | Just tcid <- leftCon t', isPrelude "Bit" tcid,
           [n] <- tyConArgs t', isTNum n,
           let width = getTNum n,
           width >= 0, width <= maxFiniteLitWidth -> Just width
      _ -> Nothing

-- The value that a literal pattern compares with in a column of type t, or
-- Nothing when that value is not statically known.  The second argument is
-- the width of a sized integer literal.  TCheck types an unsized integer
-- literal as "fromInteger v" and a sized one as "fromSizedInteger" of the
-- value masked to its width.  SizedLiteral is an open class, so the result
-- is known only for the Prelude instances: the bits themselves for Bit and
-- UInt, and their two's complement value for Int.
canonicalLitKey :: CType -> Maybe Integer -> LitKey -> Maybe LitKey
canonicalLitKey t sizedWidth k =
    case leftCon t' of
      Nothing -> Nothing
      Just tcid ->
          case (k, sizedWidth) of
            (LKInt v, Just w) -> sizedKey tcid w (v .&. lowMask w)
            (LKInt v, Nothing)
              | any (`isPrelude` tcid) ["Bit", "UInt", "Int", "Integer"] -> Just k
              | isPrelude "Real" tcid -> Just (LKReal (fromInteger v))
            (LKReal _, _) | isPrelude "Real" tcid -> Just k
            (LKChar _, _) | isPrelude "Char" tcid -> Just k
            -- BSV spells Char patterns with a string literal.  The closed
            -- Prelude instance reduces primStringToChar only for singletons;
            -- all other strings are rejected during elaboration.
            (LKStr [c], _) | isPrelude "Char" tcid -> Just (LKChar c)
            (LKStr _, _) | isPrelude "String" tcid -> Just k
            _ -> Nothing
  where
    t' = normalizeType t
    columnWidthIs w = case tyConArgs t' of
                        [n] -> isTNum n && getTNum n == w
                        _ -> False
    sizedKey tcid w bits
      | not (columnWidthIs w) = Nothing
      | isPrelude "Bit" tcid || isPrelude "UInt" tcid = Just (LKInt bits)
      | isPrelude "Int" tcid =
          Just (LKInt (if w > 0 && bits >= 2 ^ (w - 1)
                       then bits - 2 ^ w else bits))
      | otherwise = Nothing

lowMask :: Integer -> Integer
lowMask width
    | width <= 0 = 0
    | otherwise = bit (fromInteger width) - 1

hasUnknown :: NPat -> Bool
hasUnknown NUnknown = True
hasUnknown (NCon _ ps) = any hasUnknown ps
hasUnknown _ = False

-- Exhaustiveness uses an over-approximation of unknown patterns.  Redundancy
-- uses the same view for the row being queried, but never uses an unknown row
-- as a premise (see 'prior'' below).
unknownAsWild :: NPat -> NPat
unknownAsWild NUnknown = NWild
unknownAsWild (NCon cd ps) = NCon cd (map unknownAsWild ps)
unknownAsWild p = p

sizedLitWidth :: Literal -> Maybe Integer
sizedLitWidth (LInt il) = ilWidth il
sizedLitWidth _ = Nothing

litKey :: Literal -> Maybe LitKey
litKey (LInt il) = Just (LKInt (ilValue il))
litKey (LString s) = Just (LKStr s)
litKey (LChar c) = Just (LKChar c)
litKey (LReal d) = Just (LKReal d)
litKey LPosition = Nothing

-- rmPatLit folds the minus sign of a negated literal pattern into the
-- literal's value, and the literal is converted after that.
negateLitKey :: LitKey -> Maybe LitKey
negateLitKey (LKInt v) = Just (LKInt (negate v))
negateLitKey (LKReal d) = Just (LKReal (negate d))
negateLitKey _ = Nothing

-- The value of a negative unsized integer literal v in a column of type t,
-- or Nothing if the type rejects the literal, which is an error once the
-- match is elaborated.  These are the rules of the conversion primitives
-- (PrimIntegerToBit, PrimIntegerToUIntBits and PrimIntegerToIntBits in
-- IExpand): Bit n takes a literal down to -2^(n-1) and wraps it, Int n
-- takes one down to -2^(n-1), and UInt n takes none.  They hold at any
-- width, also where the column is not a finite literal domain.
negLitKey :: CType -> Integer -> Maybe LitKey
negLitKey t v =
    case (leftCon t', tyConArgs t') of
      (Just tcid, [n])
        | isTNum n, isPrelude "Bit" tcid ->
            if inRange (getTNum n) then Just (LKInt (v + 2 ^ getTNum n))
            else Nothing
        | isTNum n, isPrelude "Int" tcid ->
            if inRange (getTNum n) then Just (LKInt v) else Nothing
        | isTNum n, isPrelude "UInt" tcid -> Nothing
      _ -> Just (LKInt v)
  where
    t' = normalizeType t
    inRange w = w > 0 && v >= negate (2 ^ (w - 1))

-- ---------------------------------------------------------------------------
-- The usefulness analysis

-- Bound on the total number of matrix operations, so that pathological
-- matches degrade to "no warning" instead of blowing up compile time
-- (the analysis is exponential in the worst case, as in GHC).
type Fuel = Int

-- A column of the pattern matrix: a pattern column of the match, or the
-- Bit#(1) column of a free-variable guard atom.
data MatCol = MatType CType | MatGuardAtom

matCols :: [CType] -> [MatCol]
matCols = map MatType

-- The analysis state: the remaining fuel, plus a cache of column kinds.
-- 'colKind' resolves every constructor of the column type against the
-- symbol table; the matrix analysis asks about the same column types over
-- and over across specialization steps, so the resolution is memoized per
-- (un-normalized) column type for the duration of one warning class.  The
-- cache is keyed by 'tyKey', not by Ord Type, which can build a generated
-- type variable's name.
data St = St { stFuel :: !Fuel, stKinds :: M.Map TyKey ColKind }

mkSt :: Fuel -> St
mkSt fuel = St { stFuel = fuel, stKinds = M.empty }

spend :: St -> St
spend st = st { stFuel = stFuel st - 1 }

stColKind :: SymTab -> St -> MatCol -> (St, ColKind)
stColKind _ st MatGuardAtom = (st, CKLit (LDFinite 0 1))
stColKind r st (MatType t) =
    case tyKey t of
      Nothing -> (st, colKind r t)
      Just k ->
        case M.lookup k (stKinds st) of
          Just ck -> (st, ck)
          Nothing -> let ck = colKind r t
                     in  (st { stKinds = M.insert k ck (stKinds st) }, ck)

-- maximum number of example patterns reported for a non-exhaustive match
maxWitnesses :: Int
maxWitnesses = 4

-- maximum number of literals listed in a "not one of" witness
maxLitsListed :: Int
maxLitsListed = 8

-- Witness patterns for uncovered values
data WPat = WWild
          | WCon NConDesc [WPat]
          | WLit LitKey
          | WLitOther [LitKey]  -- any value other than these
          | WMask BitCube       -- the values of a Bit column with these bits

-- The distinct constructors at the head of the rows, each at the position
-- of its last row.
headCons :: [[NPat]] -> [NConDesc]
headCons rows = go S.empty (reverse [cd | (NCon cd _ : _) <- rows]) []
  where go _ [] acc = acc
        go seen (cd : cds) acc
          | S.member (nc_conNo cd) seen = go seen cds acc
          | otherwise = go (S.insert (nc_conNo cd) seen) cds (cd : acc)

headLits :: [[NPat]] -> [LitKey]
headLits rows = stableOrdNub [k | (NLit k : _) <- rows]

specCon :: NConDesc -> [[NPat]] -> [[NPat]]
specCon cd rows =
    [ args ++ ps | (NCon cd' args : ps) <- rows, nc_conNo cd' == nc_conNo cd ]
    ++ [ replicate arity NWild ++ ps | (NWild : ps) <- rows ]
  where arity = length (nc_argTypes cd)

-- The rows that match a value on which every constructor test fails but
-- a guard at its place takes the constructor's value: a constructor
-- pattern is a tag test, which an unused tag encoding or an undefined
-- value fails (IExpand reduces a tag test on one to False), while a guard
-- is a condition.
specGuardCon :: NConDesc -> [[NPat]] -> [[NPat]]
specGuardCon cd rows =
    [ args ++ ps | (NCon cd' args : ps) <- rows, nc_fromGuard cd',
                   nc_conNo cd' == nc_conNo cd ]
    ++ [ replicate arity NWild ++ ps | (NWild : ps) <- rows ]
  where arity = length (nc_argTypes cd)

specLit :: LitKey -> [[NPat]] -> [[NPat]]
specLit k rows =
    [ ps | (NLit k' : ps) <- rows, k' == k ]
    ++ [ ps | (NWild : ps) <- rows ]

defaultMat :: [[NPat]] -> [[NPat]]
defaultMat rows = [ ps | (NWild : ps) <- rows ]

wildHead :: [NPat] -> Bool
wildHead (NWild : _) = True
wildHead _ = False

maskHead :: [NPat] -> Bool
maskHead (NMask _ : _) = True
maskHead _ = False

-- The set of values that a row's first pattern matches in a finite literal
-- column, with the rest of the row.
rowCube :: LitDomain -> [NPat] -> Maybe (BitCube, [NPat])
rowCube dom (p : ps) = do cube <- patCube dom p; return (cube, ps)
rowCube _ [] = Nothing

litDomainSize :: LitDomain -> Maybe Integer
litDomainSize (LDFinite lo hi) = Just (hi - lo + 1)
litDomainSize LDInfinite = Nothing

domainCube :: LitDomain -> Maybe BitCube
domainCube dom@(LDFinite _ _) = do
    size <- litDomainSize dom
    width <- exactLog2 size
    return (BitCube width 0 0)
domainCube LDInfinite = Nothing

-- Finite numeric domains here always have power-of-two size.  Refuse any
-- future domain that does not, rather than silently applying bit-cube logic.
exactLog2 :: Integer -> Maybe Integer
exactLog2 n
    | n <= 0 = Nothing
    | otherwise = go 0 n
  where
    go width 1 = Just width
    go width value
      | even value = go (width + 1) (value `div` 2)
      | otherwise = Nothing

patCube :: LitDomain -> NPat -> Maybe BitCube
patCube dom pat = do
    universe <- domainCube dom
    case (dom, pat) of
      (_, NWild) -> Just universe
      (_, NUnknown) -> Just universe
      (LDFinite lo hi, NLit (LKInt v))
        | v >= lo, v <= hi ->
            Just (BitCube (bc_width universe) (lowMask (bc_width universe))
                          (v - lo))
      (LDFinite lo hi, NMask cube)
        | lo == 0, hi + 1 == 2^(bc_width cube),
          bc_width cube == bc_width universe -> Just cube
      _ -> Nothing

cubeIntersects :: BitCube -> BitCube -> Bool
cubeIntersects a b =
    bc_width a == bc_width b &&
    (((bc_value a `xor` bc_value b) .&. (bc_mask a .&. bc_mask b)) == 0)

-- Every point of the second cube is in the first cube.
cubeContains :: BitCube -> BitCube -> Bool
cubeContains outer inner =
    bc_width outer == bc_width inner &&
    (bc_mask outer .&. bc_mask inner) == bc_mask outer &&
    (((bc_value outer `xor` bc_value inner) .&. bc_mask outer) == 0)

-- If cut partially overlaps cell, this returns a bit constrained by cut but
-- not cell.  Splitting cell there makes progress toward a uniform membership
-- decision for cut.
cubeSplitBit :: BitCube -> BitCube -> Maybe Int
cubeSplitBit cut cell
    | not (cubeIntersects cut cell) = Nothing
    | cubeContains cut cell = Nothing
    | otherwise = leastSetBit (bc_mask cut .&. complement (bc_mask cell))
  where
    leastSetBit value
      | value <= 0 = Nothing
      | otherwise = Just (go 0 value)
    go n value
      | testBit value 0 = n
      | otherwise = go (n + 1) (value `shiftR` 1)

splitCube :: Int -> BitCube -> (BitCube, BitCube)
splitCube n cube =
    (cube { bc_mask = setBit (bc_mask cube) n,
            bc_value = clearBit (bc_value cube) n },
     cube { bc_mask = setBit (bc_mask cube) n,
            bc_value = setBit (bc_value cube) n })

-- Partition root until every cut either contains or is disjoint from every
-- cell.  This is symbolic in the column width: only mask bits mentioned by
-- rows are split.  Each work-list node consumes fuel, bounding the otherwise
-- exponential number of overlap regions.
partitionCubes :: Fuel -> BitCube -> [BitCube]
               -> (Fuel, Maybe [BitCube])
partitionCubes fuel root cuts = go fuel [(root, uniqueCuts)] []
  where
    uniqueCuts = S.toList (S.fromList cuts)
    go f _ _ | f <= 0 = (f, Nothing)
    go f [] acc = (f, Just (reverse acc))
    -- A cut that is disjoint from a cell, or contains it, stands in the
    -- same relation to every cell inside it.  So each cell carries only the
    -- cuts that overlap part of it, and is split at the first of them.
    -- Charge every cut comparison, so that fuel bounds the work.
    go f ((cell, cellCuts) : work) acc =
        let live = [ (cut, n) | cut <- cellCuts,
                                Just n <- [cubeSplitBit cut cell] ]
            f' = f - 1 - length cellCuts
        in  case live of
              [] -> go f' work (cell : acc)
              ((_, n) : _) ->
                  let (zero, one) = splitCube n cell
                      liveCuts = map fst live
                  in  go f' ((zero, liveCuts) : (one, liveCuts) : work) acc

-- A cell is a single value, or a set that a mask pattern denotes exactly.
-- Only a Bit column, where the domain starts at 0, has cells with free bits.
cubeWitness :: LitDomain -> BitCube -> WPat
cubeWitness (LDFinite lo _) cube
    | bc_mask cube == lowMask (bc_width cube) || lo /= 0 =
        WLit (LKInt (lo + bc_value cube))
    | bc_mask cube == 0 = WWild
    | otherwise = WMask cube
cubeWitness LDInfinite _ = WWild

-- Compute (up to maxWitnesses+1) examples of value vectors not covered by
-- the normalized pattern/guard rows.  Nothing means the fuel ran out.
uncovered :: SymTab -> St -> [MatCol] -> [[NPat]]
          -> (St, Maybe [[WPat]])
uncovered r st _ _ | stFuel st <= 0 = (st, Nothing)
uncovered r st ts [] =
    -- nothing covers anything: everything is a witness
    (spend st, Just [replicate (length ts) WWild])
uncovered r st [] rows = (spend st, Just [])
uncovered r st0 (t : ts) rows
    -- No row looks at this column, so its type has nothing to add.  In
    -- particular a struct is not expanded into its fields.
    | all wildHead rows = prefixDefault (spend st0) [WWild]
    | otherwise =
    case stColKind r st0 t of
      (st, CKData _ cons)
        | sigComplete cons -> perCon (spend st) cons []
        | otherwise ->
            -- witnesses with the missing constructors first, then keep
            -- looking inside the constructors that are present
            let missing = [ cd | cd <- cons, notPresent cd ]
                wits = if null present
                       then [WWild]
                       else [ WCon cd (map fieldWilds (nc_argTypes cd))
                            | cd <- missing ]
            in  thenPerCon (prefixDefault (spend st) wits) present
      (st, CKStruct sd) -> perCon (spend st) [sd] []
      (st, CKLit dom@(LDFinite lo hi))
        | any maskHead rows -> uncoveredFinite (spend st) dom
        | otherwise ->
            -- The rows name single values only, so the values that no row
            -- names are left to the wildcard rows.
            let lits = headLits rows
                named = S.fromList [ v | LKInt v <- lits ]
                missing = take (maxWitnesses + 1)
                               [ v | v <- [lo .. hi], not (S.member v named) ]
            in  if null missing
                then perLit (spend st) lits []
                else thenPerLit (prefixDefault (spend st)
                                     (map (WLit . LKInt) missing))
                                lits
      (st, CKLit LDInfinite) ->
          let lits = headLits rows
              wit = if null lits then WWild else WLitOther lits
          in  thenPerLit (prefixDefault (spend st) [wit]) lits
      (st, CKOpaque) -> (spend st, Just [])  -- can't analyze: assume covered
  where
    present = headCons rows
    presentNos = S.fromList (map nc_conNo present)
    notPresent cd = not (S.member (nc_conNo cd) presentNos)
    sigComplete cons = all (\ cd -> not (notPresent cd)) cons
    cap ws = take (maxWitnesses + 1) ws
    -- A constructor with several fields has no pattern that covers them
    -- with one wildcard, so give a missing constructor one per field.
    fieldWilds pt =
        case colKind r pt of
          CKStruct sd | nc_conFields sd ->
              WCon sd (replicate (length (nc_argTypes sd)) WWild)
          _ -> WWild
    -- specialize per constructor, wrapping witnesses back up
    perCon st [] acc = (st, Just (cap acc))
    perCon st (cd : cds) acc
      | length acc > maxWitnesses = (st, Just (cap acc))
      | otherwise =
        let arity = length (nc_argTypes cd)
            (st', mws) = uncovered r st (matCols (nc_argTypes cd) ++ ts)
                                          (specCon cd rows)
        in  case mws of
              Nothing -> (st', Nothing)
              Just ws ->
                  perCon st' cds
                      (acc ++ [ WCon cd (take arity w) : drop arity w
                              | w <- ws ])
    perLit st [] acc = (st, Just (cap acc))
    perLit st (k : ks) acc
      | length acc > maxWitnesses = (st, Just (cap acc))
      | otherwise =
        let (st', mws) = uncovered r st ts (specLit k rows)
        in  case mws of
              Nothing -> (st', Nothing)
              Just ws -> perLit st' ks (acc ++ [ WLit k : w | w <- ws ])
    uncoveredFinite st dom =
        case (domainCube dom, mapM (rowCube dom) rows) of
          (Just universe, Just cubeRows) ->
              case partitionCubes (stFuel st) universe (map fst cubeRows) of
                (f', Nothing) -> (st { stFuel = f' }, Nothing)
                (f', Just cells) ->
                    perCell (st { stFuel = f' }) dom cubeRows cells []
          _ -> (st, Nothing)
    perCell st _ _ [] acc = (st, Just (cap acc))
    perCell st dom cubeRows (cell : cells) acc
      | stFuel st <= 0 = (st, Nothing)
      | length acc > maxWitnesses = (st, Just (cap acc))
      | otherwise =
          let tails = [ ps | (cube, ps) <- cubeRows,
                             cubeContains cube cell ]
              (st', mws) = uncovered r st ts tails
          in  case mws of
                Nothing -> (st', Nothing)
                Just ws ->
                    perCell st' dom cubeRows cells
                            (acc ++ [ cubeWitness dom cell : w | w <- ws ])
    prefixDefault st wits =
        let (st', mws) = uncovered r st ts (defaultMat rows)
        in  case mws of
              Nothing -> (st', Nothing)
              Just ws -> (st', Just (cap [ wit : w | w <- ws, wit <- wits ]))
    thenPerCon (st, Nothing) _ = (st, Nothing)
    thenPerCon (st, Just acc) cds
      | length acc > maxWitnesses = (st, Just (cap acc))
      | otherwise = perCon st cds acc
    thenPerLit (st, Nothing) _ = (st, Nothing)
    thenPerLit (st, Just acc) ks
      | length acc > maxWitnesses = (st, Just (cap acc))
      | otherwise = perLit st ks acc

-- Is the vector qs useful w.r.t. the rows (can it match something the
-- rows do not)?  Nothing means the fuel ran out.
useful :: SymTab -> St -> [MatCol] -> [[NPat]] -> [NPat]
       -> (St, Maybe Bool)
useful r st _ _ _ | stFuel st <= 0 = (st, Nothing)
useful r st [] rows [] = (spend st, Just (null rows))
useful r st [] _ _ = (spend st, Just True)  -- shape mismatch: be quiet
useful r st _ _ [] = (spend st, Just True)
useful r st0 (t : ts) rows (q : qs) =
    case q of
      NCon cd args ->
          useful r (spend st0) (matCols (nc_argTypes cd) ++ ts)
                 ((if nc_fromGuard cd then specGuardCon else specCon) cd rows)
                 (args ++ qs)
      NLit k ->
          case stColKind r st0 t of
            -- A single value needs no partition: it is inside or outside
            -- each row's set.
            (st, CKLit dom@(LDFinite _ _)) ->
                case (patCube dom q, mapM (rowCube dom) rows) of
                  (Just point, Just cubeRows) ->
                      useful r (spend st) ts
                             [ ps | (cube, ps) <- cubeRows,
                                    cubeContains cube point ]
                             qs
                  _ -> (st, Nothing)
            (st, _) -> useful r (spend st) ts (specLit k rows) qs
      NMask _ ->
          case stColKind r st0 t of
            (st, CKLit dom@(LDFinite _ _)) -> usefulFinite (spend st) dom
            (st, _) -> (spend st, Nothing)
      NUnknown ->
          useful r (spend st0) (t : ts) rows (NWild : qs)
      NWild
        -- No row looks at this column either.
        | all wildHead rows ->
          useful r (spend st0) ts (defaultMat rows) qs
        | otherwise ->
          case stColKind r st0 t of
            -- A type's only constructor is matched without a test
            -- (IConv), so naming it covers every value.
            (st, CKData _ [cd])
              | sigComplete [cd] -> anyCon specCon (spend st) [cd]
            -- A constructor of a type with several is matched by a tag
            -- test, which a value can fail for every constructor: an
            -- unused tag encoding, or an undefined value during
            -- elaboration.  Such a value reaches a wildcard, so naming
            -- every constructor does not make a later wildcard redundant;
            -- only guards at this place (and earlier wildcards) can.
            (st, CKData _ cons)
              | any guardHead rows -> anyCon specGuardCon (spend st) cons
              | otherwise ->
                  useful r (spend st) ts (defaultMat rows) qs
            (st, CKStruct sd) -> anyCon specCon (spend st) [sd]
            (st, CKLit dom@(LDFinite lo hi))
              | any maskHead rows -> usefulFinite (spend st) dom
              | otherwise ->
                  -- The rows name single values only.  The query is useful
                  -- at a value that no row names, if there is one and the
                  -- wildcard rows leave something there, or else at one of
                  -- the named values.
                  let lits = headLits rows
                      named = S.fromList [ v | LKInt v <- lits ]
                      allNamed = toInteger (S.size named) == hi - lo + 1
                  in  if allNamed
                      then anyLit (spend st) lits
                      else case useful r (spend st) ts (defaultMat rows) qs of
                             (st', Just False) -> anyLit st' lits
                             res -> res
            (st, CKLit LDInfinite) ->
                useful r (spend st) ts (defaultMat rows) qs
            (st, CKOpaque) -> useful r (spend st) ts (defaultMat rows) qs
  where
    present = headCons rows
    presentNos = S.fromList (map nc_conNo present)
    sigComplete cons = all (\ cd -> S.member (nc_conNo cd) presentNos) cons
    anyLit st [] = (st, Just False)
    anyLit st (k : ks) =
        case useful r st ts (specLit k rows) qs of
          (st', Just False) -> anyLit st' ks
          res -> res
    guardHead (NCon cd _ : _) = nc_fromGuard cd
    guardHead _ = False
    anyCon _ st [] = (st, Just False)
    anyCon spec st (cd : cds) =
        let arity = length (nc_argTypes cd)
            (st', mu) = useful r st (matCols (nc_argTypes cd) ++ ts)
                               (spec cd rows) (replicate arity NWild ++ qs)
        in  case mu of
              Nothing -> (st', Nothing)
              Just True -> (st', Just True)
              Just False -> anyCon spec st' cds
    usefulFinite st dom =
        case (patCube dom q, mapM (rowCube dom) rows) of
          (Just queryCube, Just cubeRows) ->
              case partitionCubes (stFuel st) queryCube (map fst cubeRows) of
                (f', Nothing) -> (st { stFuel = f' }, Nothing)
                (f', Just cells) ->
                    usefulCells (st { stFuel = f' }) cubeRows cells
          _ -> (st, Nothing)
    usefulCells st _ [] = (st, Just False)
    usefulCells st _ _ | stFuel st <= 0 = (st, Nothing)
    usefulCells st cubeRows (cell : cells) =
        let tails = [ ps | (cube, ps) <- cubeRows,
                           cubeContains cube cell ]
            (st', mu) = useful r st ts tails qs
        in  case mu of
              Nothing -> (st', Nothing)
              Just True -> (st', Just True)
              Just False -> usefulCells st' cubeRows cells

-- ---------------------------------------------------------------------------
-- Witness rendering
--
-- Hand-rolled rather than reusing the CPat pretty-printers, so that the
-- examples read like the patterns a user would actually write (no
-- "tagged" on enum tags in BSV, wildcards for omitted struct fields, etc.)

isAnonFields :: NConDesc -> Bool
isAnonFields cd =
    and (zipWith isTupleField [1..] (nc_fieldIds cd))

isUnitType :: CType -> Bool
isUnitType t = case leftCon t of
                 Just i -> isPrelude "PrimUnit" i
                 Nothing -> False

isWWild :: WPat -> Bool
isWWild WWild = True
isWWild _ = False

showLitKey :: LitKey -> String
showLitKey (LKInt v) = show v
showLitKey (LKStr s) = show s
showLitKey (LKChar c) = show c
-- the literal printer gives a real the same text in both syntaxes
showLitKey (LKReal d) = ppString (LReal d)

-- collapse right-nested pairs, so tuple witnesses print as (a, b, c)
tupleElems :: NConDesc -> [WPat] -> [WPat]
tupleElems cd [w1, w2]
    | isPrelude "PrimPair" (nc_typeId cd) =
        case w2 of
          WCon cd' ws' | nc_isStruct cd', isPrelude "PrimPair" (nc_typeId cd') ->
              w1 : tupleElems cd' ws'
          _ -> [w1, w2]
tupleElems _ ws = ws

showWitness :: Bool -> [WPat] -> String
showWitness classic ws = unwords (map (showW (length ws > 1)) ws)
  where
    wild = if classic then "_" else ".*"
    showW _ WWild = wild
    -- Classic takes a negative literal without parentheses only as a
    -- whole pattern, not as an argument
    showW nested (WLit k) =
        case showLitKey k of
          s@('-' : _) | classic && nested -> "(" ++ s ++ ")"
          s -> s
    showW _ (WMask cube) =
        let digit n | not (testBit (bc_mask cube) n) = '?'
                    | testBit (bc_value cube) n = '1'
                    | otherwise = '0'
            width = fromInteger (bc_width cube) :: Int
            digits = map digit (reverse [0 .. width - 1])
        in  if classic then "0b" ++ digits
            else show (bc_width cube) ++ "'b" ++ digits
    showW _ (WLitOther ks) =
        let shown = map showLitKey (take maxLitsListed ks)
            more = if length ks > maxLitsListed then ", ..." else ""
        in  "v when v is not one of {" ++ intercalate ", " shown ++ more ++ "}"
    showW nested (WCon cd ws')
        | nc_isStruct cd = showStruct nested cd ws'
        | otherwise = showCon nested cd ws'
    conName cd = getIdBaseString (nc_name cd)
    -- a constructor and its single payload
    showCon nested cd ws' =
        let payload = case ws' of
                        [w] -> w
                        _ -> WWild
            noArg = case nc_argTypes cd of
                      [pt] -> isUnitType pt
                      _ -> True
            -- BSV writes union members as "tagged Name", but enum tags bare
            tag = if classic || nc_isEnum cd then "" else "tagged "
            body
              | noArg = tag ++ conName cd
              | otherwise =
                  case payload of
                    WCon sd fws | nc_isStruct sd, isAnonFields sd,
                                  not (null (nc_fieldIds sd)) ->
                        -- positional constructor arguments, which only
                        -- Classic can write
                        if not classic && all isWWild fws
                        then tag ++ conName cd ++ " " ++ wild
                        else tag ++ conName cd ++ " " ++
                             unwords (map (showW True) fws)
                    WCon sd fws | nc_conFields sd,
                                  not (null (nc_fieldIds sd)) ->
                        -- the constructor's own named fields
                        tag ++ conName cd ++ " " ++ showFields (fieldPats sd fws)
                    _ -> tag ++ conName cd ++ " " ++ showW True payload
            -- parenthesize nested constructor patterns: in Classic only
            -- when there is a payload, in BSV any nested "tagged"
            needParen = nested && (if classic then not noArg
                                   else not (null tag))
        in  if needParen then "(" ++ body ++ ")" else body
    showStruct nested cd ws'
      | isPrelude "PrimPair" (nc_typeId cd) =
          let es = tupleElems cd ws'
              open = if classic then "(" else "{"
              close = if classic then ")" else "}"
          in  open ++ intercalate ", " (map (showW False) es) ++ close
      | null (nc_fieldIds cd) = if classic then "()" else "{}"
      | otherwise =
          let body = getIdBaseString (nc_typeId cd) ++ " " ++
                     showFields (fieldPats cd ws')
          in  if nested then "(" ++ body ++ ")" else body
    -- only show the interesting (non-wildcard) fields, unless that
    -- would show nothing at all
    fieldPats cd ws' =
        let named = zip (nc_fieldIds cd) ws'
            interesting = [ nw | nw@(_, w) <- named, not (isWWild w) ]
        in  if null interesting then take 1 named else interesting
    showFields fps =
        let sep = if classic then " = " else ": "
        in  "{ " ++
            intercalate ", " [ getIdBaseString f ++ sep ++ showW False w
                      | (f, w) <- fps ] ++ " }"

-- ---------------------------------------------------------------------------
-- The checker

describeCtx :: PatMatchContext -> String
describeCtx PMCase = "this case expression"
describeCtx (PMDef i name)
    | isBadId i || isRenamingId i = "this pattern match"
    | getIdBaseString i == "_lam" = "this lambda expression"
    | otherwise = "the clauses for `" ++ name ++ "'"

-- Check one obligation, producing warnings for non-exhaustive matching
-- and redundant arms.  Runs on the typechecked package, so 'pmo_type' and
-- the typed rows are fully resolved.
checkPatMatches :: Flags -> SymTab -> PatMatchObligation -> [WMsg]
checkPatMatches flags r o
    | not doIncomplete && not doOverlap = []
    | length colTypes < pmo_ncols o = []
    | otherwise =
        case mapM normRow (pmo_rows o) of
          Nothing -> []  -- something we cannot analyze; stay quiet
          Just nrows -> incompleteWarnings nrows ++ redundantWarnings nrows
  where
    doIncomplete = warnIncompletePatterns flags
    doOverlap = warnOverlappingPatterns flags
    ctxStr = describeCtx (pmo_ctx o)
    -- the signature may name the argument types only through a synonym
    (argTypes, _) = getArrows (normalizeType (pmo_type o))
    colTypes = take (pmo_ncols o) argTypes
    nSourceCols = length colTypes

    -- A case on a plain Bool variable.  A guard that names the variable
    -- tests the matched value, so it is folded into the pattern column
    -- like a guard on a pattern variable.
    (scrutVar, scrutBools) =
        case (pmo_scrutVar o, colTypes) of
          (Just v, [t]) | isBoolType t, CKData _ cds <- colKind r t ->
              (Just v, Just cds)
          _ -> (Nothing, Nothing)

    normRow row = do
        typedRow <- pmr_typed row
        let sourcePats = pmr_sourcePats row
            typedPats = pmtr_pats typedRow
        if length sourcePats /= nSourceCols ||
           length typedPats /= nSourceCols
          then Nothing
          else do
            let built = zipWith4 (buildCoveragePat r)
                                 (map rootCoveragePlace [0..])
                                 colTypes
                                 sourcePats
                                 typedPats
                (coveragePats, binderLists) = unzip built
                binders = concat binderLists
                rowVars = S.unions (map getPV sourcePats)
                guard = buildCoverageGuard rowVars scrutVar binders
                           (pmr_sourceQuals row) (pmtr_qualGroups typedRow)
            nps <- mapM (normCoveragePat r) coveragePats
            let bools = case boolCons r binders of
                          Nothing -> scrutBools
                          found -> found
            return (row, nps, vetGuard bools nps guard, bools)

    -- Demote a guard to unknown when any of its pattern-place atoms cannot
    -- be folded into this row's pattern vector (for example, the place is
    -- inside an opaque node).  After this check, folding a cube in
    -- 'guardedVector' can only fail by contradicting the patterns.
    vetGuard bools nps guard
        | all foldable [pl | CoveragePatternPlace pl
                               <- S.toList (guardFormulaAtoms guard)] = guard
        | otherwise = CoverageGuardUnknown
      where
        foldable pl = case foldPlaceAtom bools nps pl True of
                        Nothing -> False
                        Just _ -> True

    -- Only free-variable atoms become matrix columns; pattern-place atoms
    -- are folded into the pattern vector itself (see 'foldPlaceAtom').
    guardAtoms nrows = S.toList (S.unions
        [S.filter isFreeAtom (guardFormulaAtoms guard)
        | (_, _, guard, _) <- nrows])
      where
        isFreeAtom (CoverageFreeVariable _) = True
        isFreeAtom (CoveragePatternPlace _) = False

    matrixTypes atoms =
        matCols colTypes ++ replicate (length atoms) MatGuardAtom

    -- The vector matched by one cube of a row's guard: the row's patterns
    -- constrained by the cube's pattern-place assignments, then one column
    -- per free-variable atom.  Nothing if the cube contradicts the patterns
    -- (the cube matches nothing).
    guardedVector atoms bools nps cube = do
        nps' <- foldPlaces nps [ (pl, v)
                               | (CoveragePatternPlace pl, v) <- M.toList cube ]
        return (map unknownAsWild nps' ++ guardCubePats atoms cube)
      where
        foldPlaces ps [] = Just ps
        foldPlaces ps ((pl, v) : rest) =
            case foldPlaceAtom bools ps pl v of
              Just (Just ps') -> foldPlaces ps' rest
              Just Nothing -> Nothing
              -- unreachable: 'vetGuard' pre-checked every place atom
              Nothing -> Nothing

    guardedVectors atoms bools nps cubes =
        [ vec | Just vec <- map (guardedVector atoms bools nps) cubes ]

    -- Unknown guards retain the historical conservative policy and do not
    -- contribute to completeness.  Fuel exhaustion is different: the flag's
    -- contract is to issue no conclusion, so abort this warning class.
    coverMatrix fuel atoms = go fuel []
      where
        go f acc [] = (f, Just (reverse acc))
        go f acc ((_, _, CoverageGuardUnknown, _) : rows) = go f acc rows
        go f acc ((_, nps, guard, bools) : rows) =
          case guardCubes f guard of
            (f', Nothing) -> (f', Nothing)
            (f', Just cubes) ->
              let vectors = guardedVectors atoms bools nps cubes
              in  go f' (reverse vectors ++ acc) rows

    incompleteWarnings nrows
      | not doIncomplete = []
      | otherwise =
        let atoms = guardAtoms nrows
        in case coverMatrix (patternCheckFuel flags) atoms nrows of
             (_, Nothing) -> []
             (fuel, Just matrix) ->
               case snd (uncovered r (mkSt fuel)
                                   (matrixTypes atoms) matrix) of
                 Just ws@(_:_) ->
                   -- Examples that differ only in guard columns print the
                   -- same, so list each text once.
                   let shown = take maxWitnesses (stableOrdNub
                                   (map (showWitness (isClassic ()) .
                                         take nSourceCols) ws))
                       truncated = length ws > maxWitnesses
                   in  [(pmo_pos o,
                         WNonExhaustivePattern ctxStr shown truncated)]
                 _ -> []

    redundantWarnings nrows
      | not doOverlap = []
      | otherwise = go (mkSt (patternCheckFuel flags)) [] nrows
      where
        atoms = guardAtoms nrows
        tys = matrixTypes atoms

        go _ _ [] = []
        go st _ _ | stFuel st <= 0 = []
        go st prior ((row, nps, guard, bools) : rest) =
              case rowVectors (stFuel st) bools nps guard of
                (_, Nothing) -> []
                (fuel1, Just (queries, premises)) ->
                  case usefulAny (st { stFuel = fuel1 }) prior queries of
                    (_, Nothing) -> []
                    (st2, Just isUseful) ->
                      -- 'useful' does not depend on the order of the rows
                      let prior' = if any hasUnknown nps
                                   then prior
                                   else premises ++ prior
                          warnings =
                            if not (pmr_gen_dflt row) && not isUseful
                            then [(pmr_pos row,
                                   WRedundantPattern ctxStr (showRow row)
                                       (null queries))]
                            else []
                      in  warnings ++ go st2 prior' rest
          where
            rowVectors f _ ps CoverageGuardUnknown =
              let query = map unknownAsWild ps ++ replicate (length atoms) NWild
              in  (f, Just ([query], []))
            rowVectors f bools ps g =
              case guardCubes f g of
                (f', Nothing) -> (f', Nothing)
                (f', Just cubes) ->
                  let vectors = guardedVectors atoms bools ps cubes
                  in  (f', Just (vectors, vectors))

        -- A source row whose guard has several cubes is redundant only when
        -- every satisfying cube is already covered.  A guard with no
        -- satisfiable cube (False, or contradicting its own patterns) is
        -- unreachable.
        usefulAny st _ [] = (st, Just False)
        usefulAny st prior (query:queries) =
          case useful r st tys prior query of
            (st', Nothing) -> (st', Nothing)
            (st', Just True) -> (st', Just True)
            (st', Just False) -> usefulAny st' prior queries

        -- The arguments of a clause with several are each written as an
        -- argument: a constructor with fields goes in parentheses.
        showRow row =
            case pmr_sourcePats row of
              [p] -> pfpString p
              ps -> unwords (map showArg ps)
        showArg p =
            let p' = if isClassic () then tuplePat p else p
                prec = case p' of
                         CPCon _ [] -> 0
                         _ -> maxPrec
            in  init (pretty 100000 100000 (pfPrint PDReadable prec p'))
        -- The Classic printer has tuple syntax only for the typed form of
        -- a tuple pattern.
        tuplePat (CPCon c [p1, p2])
          | isCommaId c = CPstruct (Just True) idPrimPair
                              [(idPrimFst, tuplePat p1), (idPrimSnd, tuplePat p2)]
        tuplePat (CPCon c ps) = CPCon c (map tuplePat ps)
        tuplePat (CPCon1 ti c p) = CPCon1 ti c (tuplePat p)
        tuplePat (CPstruct mb c fs) =
            CPstruct mb c [ (f, tuplePat p) | (f, p) <- fs ]
        tuplePat (CPAs v p) = CPAs v (tuplePat p)
        tuplePat p = p
