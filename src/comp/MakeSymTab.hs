{-# LANGUAGE CPP #-}
{-# LANGUAGE PatternGuards #-}
module MakeSymTab(
                  mkSymTab, mkSymTabWithWarnings,
                  getPackagesUsedInTypes,
                  cConvInst,
                  convCQType, convCQTypeWithAssumps,
                  convCType, convCTypeWithKind,
                  ) where

#if defined(__GLASGOW_HASKELL__) && (__GLASGOW_HASKELL__ >= 804)
import Prelude hiding ((<>))
#endif

import Data.List
import Control.Monad(when)
import Control.Monad.Except(throwError)
import qualified Data.Set as S
import qualified Data.Map as M

import Data.Either(partitionEithers)
import PredTrie
import FStringCompat(concatFString)
import PFPrint
import PreStrings(fsTilde)
import PreIds
import Id
-- for PPrint and PVPrint Id instances
import IdPrint()
import Error(internalError, EMsg, EMsgs(..), ErrMsg(..),
             ErrorHandle, bsError, bsErrorUnsafe, bsWarning)
import CSyntax
import CSyntaxUtil(isEnum)
import SymTab
import CType
import CFreeVars(getFTCDn, getVDefIds, getFTyCons)
import StdPrel
import InferKind(inferKinds)
import Type(fn, tArrow, HasKind(..))
import Pred
import Scheme
import Pragma
import Assump
import Subst
import Changed(Changed(..), changed2, changed3, changedOr, changedOrId)
import qualified KIMisc as K
import Data.Maybe
import Unify
import IOUtil(progArgs)
import Util
import SCC(tsort)
import Debug.Trace(traceM)

doTraceKI :: Bool
doTraceKI = "-trace-kind-inference" `elem` progArgs

doTraceOverlap :: Bool
doTraceOverlap = "-trace-instance-overlap" `elem` progArgs

-- Use the legacy flat-list instance index (pre-trie).
-- Pass -legacy-inst-index to bsc to select this path, e.g. for comparison.
useLegacyInstIndex :: Bool
useLegacyInstIndex = "-legacy-inst-index" `elem` progArgs

mkSymTab :: ErrorHandle -> CPackage -> IO SymTab
mkSymTab = mkSymTab' False

-- Also emit instance-hygiene warnings (fundep coverage).  Used for the
-- first symbol table built from the user-written package; the
-- pipeline re-derives symbol tables from transformed packages several
-- times, which must not repeat the warnings.
mkSymTabWithWarnings :: ErrorHandle -> CPackage -> IO SymTab
mkSymTabWithWarnings = mkSymTab' True

mkSymTab' :: Bool -> ErrorHandle -> CPackage -> IO SymTab
mkSymTab' warn errh (CPackage mi _ imps impsigs _ ds _) =
    let
        mmi = Just mi

        -- ---------------
        -- initial symbol table

        -- the types which are built into the compiler
        -- (not defined in the Prelude etc)
        -- (filtering out numeric and string types is ok because all of the
        -- prelude types have identifiers)
        preTypes' = [(i, ti) | ti@(TypeInfo (Just i) _ _ _ _) <- preTypes]

        -- populate an initial symbol table with the pre-defined items
        -- (note that Prelude classes have recursive access to other classes)
        spre = emptySymtab
                   `addTypesUQ` preTypes'      -- pre-defined types
                   `addVarsUQ` preValues       -- pre-defined values
                   `addClassesUQ` (preClasses symT) -- pre-defined classes

        -- instances from the imported packages
        iinstqs = nub [ (i, qt) | CImpSign _ _ (CSignature _ _ _ ds) <- impsigs,
                                  CIinstance i qt <- ds ]
        qconv qt =
                case convCQType symT qt of
                Left msg -> bsErrorUnsafe errh [msg]
                Right pt -> pt

        cls_fd = -- classes are exported both concretely and abstractly
                 [ (iKName ik, vs, fds) | CImpSign _ _ (CSignature _ _ _ ids) <- impsigs,
                                          Cclass _ _ ik vs fds _ _ <- ids ] ++
                 [ (iKName ik, vs, fds) | CImpSign _ _ (CSignature _ _ _ ids) <- impsigs,
                                          CIclass _ _ ik vs fds _ _ <- ids ] ++
                 [ (qualId mi (iKName ik), vs, fds) | Cclass _ _ ik vs fds _ _ <- ds ]

        -- XXX imported fundeps don't need to be checked
        -- but it is simpler to check them while converting to bss
        fundepErrs = concatMap chkFunDeps cls_fd

        -- instances from this package and from the imports
        -- unsorted because we handle this at the class level
        insts :: QInsts
        insts = [ QInst mi (qconv qt) | Cinstance qt _ <- ds ] ++
                [ QInst mi (qconv qt) | (mi, qt) <- iinstqs ]

        -- a symbol table containing all pre-defined items and all items
        -- from imported packages (except instances and classes)
        -- instances and classes are handled later because of error-handling
        (simp, impClsErrs) = foldl (addImpSyms errh insts) (spre, []) impsigs

        -- all types available to this packaged (predefined and imported)
        preIds = S.fromList (map fst (getAllTypes simp))

        -- ---------------
        -- Errors

        -- the type definitions
        tdefs = filter isTDef ds
        -- the qualified and unqualified names of the types defined here,
        -- plus types already defined
        dids = S.unions (map (getVD mi) tdefs) `S.union` preIds

        -- multiple definitions for the same Id
        dis = filter ((> 1) . length) . group . sort . concatMap getVDefIds $ ds
        -- undefined type references
        uids = filter (not . isTypeEqDictId)
                      (S.toList (S.unions (map getFTCDn ds) `S.difference` dids))

        -- check for recursive type synonyms
        type_syn_map = [ (iKName i, S.toList $ getFTyCons t)
                             | (Ctype i _ t) <- tdefs ]
        rec_type_syn_sccs = case (tsort type_syn_map) of
                              Right _ -> []
                              Left sccs -> sccs

        errMultipleDef (i:i':_) =
            let (pos1, pos2) = sortPair (getIdPosition i, getIdPosition i')
            in  (pos2, EMultipleDecl (pfpString i) pos1)
        errMultipleDef is =
            internalError ("MakeSymTab.mkSymTab.errMultipleDef: " ++ show is)
        errUnboundTyCon i = (getIdPosition i, EUnboundTyCon (pfpString i))
        errRecTypeSyn :: [Id] -> EMsg
        errRecTypeSyn scc = (getPosition scc,
                             ETypeSynRecursive (map pfpString scc))

        -- ---------------
        -- Build the symbol table

        -- kind inference
        miks = inferKinds mi simp ds
        iks = case miks of
                  Left msg -> bsErrorUnsafe errh [msg]
                  Right iks -> tracep doTraceKI ("iks: " ++ ppReadable iks) $ iks

        mkQuals = mkDefaultQuals -- always unqualify

        -- Nothing as src_pkg means "defined in the current package being compiled"
        local_pkg = Nothing

        -- previous symbol table with types and classes added
        (symT, clsErrs) = mkTypeSyms errh mkQuals mmi local_pkg iks ds insts simp

        -- Check for type functions in non-determined instance head positions.
        -- They are only permitted in positions that are soley determined by
        -- functional dependencies and never used for instance matching.
        -- This must happen on the raw definitions before context reduction
        -- expands type functions in instance heads.
        instHeadCheck = foldr seq ()
            [ checkNoTypeFunInHead errh symT mi c (tyConArgs t)
            | Cinstance (CQType _ t) _ <- ds
            , let c = fromJustOrErr "mkSymTab: leftCon" (leftCon t) ]

        -- Warn when an instance of a coherent class leaves a
        -- fundep-determined position underdetermined: a variable in a
        -- determined position of the instance head that is not a
        -- function of the input positions -- directly or through the
        -- closure of the instance's proviso fundeps (numeric classes
        -- included) -- means the same inputs can match with many
        -- different results, so nothing premised on the dependency
        -- can rely on that instance.
        -- `incoherent' classes have declared exactly that and are
        -- exempt.
        covWarns =
            [ (getPosition t,
               WFunDepCoverage (pfpString t) (pfpString c)
                               (map pfpString uncovered))
            | Cinstance (CQType provisos t) _ <- ds
            , Just c <- [leftCon t]
            , Just cls <- [findSClass symT (CTypeclass c)]
            , allowIncoherent cls /= Just True
            , not (null (funDeps cls))
              -- compare the expanded types: a synonym can drop some of
              -- its parameters or hide the variables it expands to
            , let norm = expandSyn . updTypes symT
                  args = map norm (tyConArgs t)
                  predAdds acc (CPred (CTypeclass pc) pts0) =
                      let pts = map norm pts0
                      in  case findSClass symT (CTypeclass pc) of
                            Just pcls
                              | not (null (funDeps pcls))
                              , all ((== length pts) . length) (funDeps pcls)
                              -> foldl' (rowAdd pts) acc (funDeps pcls)
                            _ -> acc
                  rowAdd pts acc prow =
                      let p_in = S.fromList $ concat
                              [ tv a | (a, d) <- zip pts prow, not d ]
                          p_out = S.fromList $ concat
                              [ tv a | (a, d) <- zip pts prow, d ]
                      in  if p_in `S.isSubsetOf` acc
                            then acc `S.union` p_out
                            else acc
                  closure vs =
                      let vs' = foldl' predAdds vs provisos
                      in  if vs' == vs then vs else closure vs'
                  rowUncovered row =
                      let sideVars det =
                              concat [ tv a | (a, d) <- zip args row, d == det ]
                          covered = closure (S.fromList (sideVars False))
                      in  filter (`S.notMember` covered) (sideVars True)
                  -- one warning for the instance, naming each variable
                  -- once, in the order in which the instance writes them
                  uncovered = stableOrdNub $ concatMap rowUncovered
                                  [ row | row <- funDeps cls
                                        , length row == length args ]
            , not (null uncovered)
            ]

        localTDefIds = S.unions (map (getVD mi) tdefs)
        builtInInstErrs =
            [ (getPosition t, ECannotDeclareTypeEqInstance)
            | Cinstance (CQType _ t) _ <- ds
            , Just c <- [leftCon t]
            , not (S.member c localTDefIds)
            , Just cls <- [findSClass simp (CTypeclass c)]
            , name cls == CTypeclass idTypeEq ]

        whereConPredErrs =
            [ msg
            | Cdata { cd_original_summands = ocs } <- ds
            , cos <- ocs
            , Just cqt@(CQType (_:_) _) <- [cos_con_type cos]
            , Left msg <- [convCQType symT cqt] ]

        allClsErrs = builtInInstErrs ++ whereConPredErrs ++ (instHeadCheck `seq` (impClsErrs ++ clsErrs))

        -- finally, add constructors, fields, and variables
        -- XXX and something about top vars?
        -- XXX and something about instances?
        final_symT =
            let s1 = symAddCons mkQuals mmi local_pkg symT ds
                s2 = symAddFields mkQuals mmi local_pkg s1 ds
                s3 = symAddVars mkQuals mmi local_pkg s2 ds
            in  case (getTopVars s3 mmi local_pkg ds) of
                    Left msgs -> bsError errh (errmsgs msgs)
                    Right vs  ->
                        -- The key is built from the converted head, as in
                        -- doInst: the conversion picks the TypeEq class of
                        -- the argument kind.
                        let ivs = [ let _ :=> t = qconv qt
                                        i = mkInstId mi t
                                        a = i :>: mustConvCQType s3 [] qt
                                    in  (i, VarInfo VarDefn a Nothing Nothing)
                                  | (mi, qt) <- iinstqs ]
                        in  return $ s3 `addVarsUQ` vs `addVarsUQ` ivs

        -- ---------------
    in
        --trace (ppReadable (S.toList dids)) $
        -- XXX consider reporting multiple error groups at the same time
        if not (null dis) then
            bsError errh (map errMultipleDef dis)
        else if not (null uids) then
            bsError errh (map errUnboundTyCon uids)
        else if not (null rec_type_syn_sccs) then
            bsError errh (map errRecTypeSyn rec_type_syn_sccs)
        else if not (null fundepErrs) then
            bsError errh fundepErrs
        else if not (null allClsErrs) then
            bsError errh allClsErrs
        else do
            when (warn && not (null covWarns)) $ bsWarning errh covWarns
            -- report the kind inference error safely
            case miks of
                Left msg -> bsError errh [msg]
                Right iks -> final_symT


updTypes :: SymTab -> Type -> Type
updTypes r (TCon (TyCon i _ _)) =
    case findType r i of
    Just (TypeInfo (Just i') k _ ti _) -> TCon (TyCon i' (Just k) ti)
    Just (TypeInfo Nothing k _ ti _) ->
        internalError ("updTypes: unexpected numeric or string type:" ++ ppReadable i)
    Nothing -> internalError ("updTypes " ++ ppReadable i)
updTypes r (TAp f a) = TAp (updTypes r f) (updTypes r a)
updTypes r t = t


-- ---------------
-- Package usage tracking for unused import warnings
-- (See GenSign.hs for a description of the three-phase approach.)

-- Extract packages referenced by type constructors in package definitions
-- (Phase 1 of unused import detection).
-- Runs after mkSymTab but before type checking, capturing type synonym
-- uses before they are expanded away. Type synonyms are expanded recursively
-- to find all transitively referenced packages.
getPackagesUsedInTypes :: SymTab -> CPackage -> S.Set Id
getPackagesUsedInTypes symtab (CPackage _ _ _ _ _ ds _) =
    let directTyCons = S.unions (map getFTCDn ds)
    in  S.unions (map (getPackagesForType symtab) (S.toList directTyCons))

-- For a type constructor, get its source package and recursively expand
-- if it's a type synonym. Non-synonym types (data, struct, abstract) are
-- not recursed into. Returns empty set for local types (ti_pkg = Nothing).
getPackagesForType :: SymTab -> Id -> S.Set Id
getPackagesForType symtab tycon =
    case findType symtab tycon of
        Just (TypeInfo { ti_pkg = Just pkg, ti_sort = TItype _ rhs }) ->
            -- Type synonym from imported package: record package and recurse
            let rhsTyCons = getFTyCons rhs
                recursivePkgs = S.unions (map (getPackagesForType symtab) (S.toList rhsTyCons))
            in  S.insert pkg recursivePkgs
        Just (TypeInfo { ti_pkg = Just pkg }) ->
            -- Non-synonym from imported package: record package only
            S.singleton pkg
        _ -> S.empty  -- Not found or local type (ti_pkg = Nothing)

-- ---------------

data QInst = QInst Id (Qual CType)

-- QInsts are directly associated with the instances they name
-- via mkInstId (modulo duplicate instance errors)
instance Eq QInst where
  (QInst mi1 (_ :=> t1)) == (QInst mi2 (_ :=> t2)) =
      mkInstId mi1 t1 == mkInstId mi2 t2

instance Ord QInst where
  compare (QInst mi1 (_ :=> t1)) (QInst mi2 (_ :=> t2)) =
      compare (mkInstId mi1 t1) (mkInstId mi2 t2)

type QInsts = [QInst]

instance PPrint QInst where
  pPrint d p (QInst i qt) = text "(QInst" <+> pPrint d p i <+> pPrint d p qt <> text ")"

instance Show QInst where
  show qi = ppReadable qi

-- typeclass instance head partial order
-- to handle overlapping instances
-- Left LT means ts1 strictly more specific than ts2
-- (should come earlier in instance list)
-- Left EQ means ts1 == ts2
-- (modulo alpha renaming and the like)
-- (i.e. duplicate instance error if not ordered on other fundeps)
-- Left GT means ts2 strictly less specific than ts1
-- (should come later in the instance list)
-- Right False means no overlap
-- (no contribution to partial order)
-- Right True means bad overlap
-- (report an error)
orderInstHead :: [Type] -> [Type] -> Either Ordering Bool
orderInstHead ts1 ts2 =
  case (mu1, mu2) of
    (Nothing, Nothing) -> Right False
    -- ts1 substitution instance of ts2 only
    (Nothing, Just _) -> Left GT
    -- ts2 substitution instance of ts1 only
    (Just _, Nothing) -> Left LT
    (Just s1, Just s2) ->
        case (okSubst vs1 s1, okSubst vs2 s2) of
          (True, True)   -> Left EQ
          (False, True)  -> Left GT
          (True, False)  -> Left LT
          (False, False) -> Right True
  where vs1 = tv ts1
        vs2 = tv ts2
        -- Overlap asks whether any type could satisfy both heads.
        -- It is answered by unifying fully and then attributing
        -- direction by inspecting whose variables the substitution
        -- had to bind (okSubst).  mguModal keeps each head's own
        -- variables substitutable -- the strict mgu would refuse the
        -- binding outright and orthogonal overlaps (each head concrete
        -- in a different position) would look disjoint.
        mu1 = mguModal vs1 ts1 ts2
        mu2 = mguModal vs2 ts2 ts1
        okSubst vs (s,eqs) = not (any (flip elem $ vs) (getSubstDomain s)) && null eqs

cmpQInsts :: [[Bool]] -> QInst -> QInst -> Either EMsg (Maybe Ordering)
cmpQInsts bss q1@(QInst _ (_ :=> t1)) q2@(QInst _ (_ :=> t2)) = do

  let t1' = expandSyn t1
  let t1_vs = tv t1'

  let t2' = expandSyn t2
  let t2_vs = tv t2'

  let (Forall t1_ks (_ :=> sc1)) = quantify t1_vs ([] :=> t1')
  let (Forall t2_ks (_ :=> sc2)) = quantify t2_vs ([] :=> t2')

  -- replace all the tvs to avoid accidental tv overlap
  -- don't use tmpTyVarIds since they might be in t1_vs or t2_vs
  let tvs = zipWith tVarKind tmpVarIds (t1_ks ++ t2_ks)
  let t1_vs'' = take (length t1_vs) tvs
  let t2_vs'' = take (length t2_vs) (drop (length t1_vs) tvs)

  let t1'' = inst (map TVar t1_vs'') sc1
  let t2'' = inst (map TVar t2_vs'') sc2

  case (splitTAp t1'', splitTAp t2'') of
    ((TCon (TyCon cls1 _ _), ts1),
     (TCon (TyCon cls2 _ _), ts2))| cls1 == cls2 -> do
      when (length ts1 /= length ts2) $
        internalError ("inconsistent class instances: " ++
                       ppReadable ((t1, t1', cls1, ts1), (t2, t2', cls2, ts2)))
      let fd_heads ts = map (flip boolCompress $ ts) (map (map not) bss)
          orders = zipWith orderInstHead (fd_heads ts1) (fd_heads ts2)
          instsPP = ppReadable ((t1, t1', t1''), (t2, t2', t2''))
          succ ord = do
            when doTraceOverlap $
              traceM("inst overlap ok (" ++ show ord ++ "): " ++ instsPP)
            Right $ Just ord
          fail err = do
            when doTraceOverlap $
              traceM ("inst overlap bad: " ++ instsPP)
            Left err
      case (partitionEithers orders) of
        (ords, []) | any (== LT) ords && not (any (== GT) ords) -> succ LT
                   | any (== GT) ords && not (any (== LT) ords) -> succ GT
                   -- XXX duplicate instance error vs overlap error?
                   | all (== EQ) ords -> fail (mkDuplicateError q1 q2)
                   | otherwise -> fail (mkOverlapError q1 q2)
        ([], bads) | or bads -> fail (mkOverlapError q1 q2)
                   | otherwise -> return Nothing
        -- XXX unify with some fundeps but not others?
        otherwise -> fail (mkOverlapError q1 q2)
       -- different classes, so error (we sort on class level now)
    _ -> internalError ("cmpQInsts (different classes): " ++ ppReadable (q1, q2))


-- equally specific instance heads are the same after alpha-renaming
mkDuplicateError :: QInst -> QInst -> EMsg
mkDuplicateError q1@(QInst _ (_ :=> t1)) q2@(QInst _ (_ :=> t2)) =
  (getPosition t2, EDuplicateInstance (pfpString t1) (getPosition t1))


-- bad overlapping instances (i.e. cannot be ordered)
mkOverlapError :: QInst -> QInst -> EMsg
mkOverlapError q1@(QInst _ (_ :=> t1)) q2@(QInst _ (_ :=> t2)) =
  (getPosition t1, EBadInstanceOverlap (pfpString t1) (pfpString t2) (getPosition t2))

chkFunDeps :: (Id, [Id], CFunDeps) -> [EMsg]
chkFunDeps (cls, vs, fds) =
  let
      -- since we want to report several fds in one error message,
      -- return a tuple:  (not full, overlap, extra vars, empty)
      chkOne fd@(as0, bs0) =
          let -- XXX warn if one side has duplicates?
              as = nub as0
              bs = nub bs0
              fd_vars = as ++ bs
              missing = any (\v -> v `notElem` fd_vars) vs
              overlap = as `intersect` bs
              extra = filter (\v -> v `notElem` vs) fd_vars
              empty = (null as) || (null bs)
          in  (fd, (missing, overlap, extra, empty))

      chks = map chkOne fds

      cls_pos = getPosition cls
      cls_str = pfpString (unQualId cls)
      v_strs = map pfpString vs

      notfull_errs =
        let notfull_fds = [ fd | (fd, (True, _, _, _)) <- chks ]
            notfull_fd_strs = mapFst (map pfpString) $
                                 mapSnd (map pfpString) notfull_fds
        in  if (null notfull_fds)
            then []
            else [(cls_pos,
                   EClassFundepsNotFull cls_str v_strs notfull_fd_strs)]

      overlap_errs =
        let overlap_fds = [ (fd, badvs) | (fd, (_, badvs, _, _)) <- chks
                                        , not (null badvs) ]
        in  if (null overlap_fds)
            then []
            else [(cls_pos, EClassFundepsOverlap cls_str)]

      extra_errs =
        let extra_vs = nub $ concat [ badvs | (_, (_, _, badvs, _)) <- chks ]
            extra_v_strs = map pfpString extra_vs
        in  if (null extra_vs)
            then []
            else [(cls_pos, EClassFundepsExtra cls_str extra_v_strs)]

      empty_errs =
        let empty_fds = [ fd | (fd, (_, _, _, True)) <- chks ]
        in  if (null empty_fds)
            then []
            else [(cls_pos, EClassFundepsEmpty cls_str)]
  in
      notfull_errs ++ overlap_errs ++ extra_errs ++ empty_errs

symAddCons :: (Id -> [Id]) -> Maybe Id -> Maybe Id -> SymTab -> [CDefn] -> SymTab
symAddCons mkQuals mi src_pkg s ds =
    addCons mkQuals s $ concatMap (getCons mi src_pkg s) ds

symAddFields :: (Id -> [Id]) -> Maybe Id -> Maybe Id -> SymTab -> [CDefn] -> SymTab
symAddFields mkQuals mi src_pkg s ds =
    addFields mkQuals s
        [(i, FieldInfo si vis n a ifcPragmas def_cs mOrigType src_pkg tvIds)
             | (si, n, a@(i :>: _), vis, ifcPragmas, def_cs, mOrigType, tvIds)
                   <- concatMap (getFields mi s) ds]

symAddVars :: (Id -> [Id]) -> Maybe Id -> Maybe Id -> SymTab -> [CDefn] -> SymTab
symAddVars mkQuals mi src_pkg s ds =
    addVars mkQuals s [(i, VarInfo VarMeth a Nothing src_pkg)
                        | a@(i :>: _) <- concatMap (getMethods mi s) ds]

cConvInst :: ErrorHandle -> SymTab -> CPackage -> CPackage
cConvInst errh r (CPackage mi exps imps impsigs fixs ds includes) =
        CPackage mi exps imps impsigs fixs (map (convInst errh mi r) ds) includes

-- Check that no type function (TIatf) appears in the instance head.
-- Only checks non-determined positions (positions not determined by a fundep).
checkNoTypeFunInHead :: ErrorHandle -> SymTab -> Id -> Id -> [CType] -> ()
checkNoTypeFunInHead errh r mi clsId args =
    let -- A position is safe for type functions only if it is determined
        -- (True) in EVERY functional dependency.  This ensures the position
        -- is never used as a source for instance matching.
        determinedIdxs = case findSClass r (CTypeclass clsId) of
              Just cls | not (null (funDeps cls)) ->
                S.fromList [ idx | idx <- [0 .. length (head (funDeps cls)) - 1]
                           , all (\bs -> bs !! idx) (funDeps cls) ]
              _ -> S.empty
        isTypeFun i | Just (TypeInfo _ _ _ (TIatf {}) _) <- findType r i = True
                    | otherwise = False
        findTypeFun (TCon (TyCon i _ (TIatf {}))) = [(getPosition i, i)]
        findTypeFun (TCon (TyCon i _ _))
            | isTypeFun i = [(getPosition i, i)]
            | otherwise = []
        findTypeFun (TAp f a) = findTypeFun f ++ findTypeFun a
        findTypeFun _ = []
        -- Only check non-determined positions
        nonDetArgs = [ arg | (idx, arg) <- zip [0..] args
                     , not (S.member idx determinedIdxs) ]
        found = concatMap findTypeFun nonDetArgs
    in if null found then ()
       else bsErrorUnsafe errh
                [ (pos, EATFInInstanceHead (pfpString tfId))
                | (pos, tfId) <- found ]

convInst :: ErrorHandle -> Id -> SymTab -> CDefn -> CDefn
convInst errh mi r di@(Cinstance qt@(CQType _ t) ds) =
    let c = fromJustOrErr "convInst: leftCon" (leftCon t)
        cls = mustFindClass r (CTypeclass c)
        instanceArgs = tyConArgs t
        clsMethType i = case schemes of
                         -- relying on the class arguments being the first variables in the scheme
                         [(sc@(Forall ks qt))] ->
                             let nHdr = length instanceArgs
                                 visOwn = max 0 (scVisibleCount sc - nHdr)
                                 ks' = drop nHdr ks
                                 avoidSet = S.fromList [ getTyVarId v | a <- instanceArgs, v <- tv a ]
                                 ownVarIds = take visOwn
                                               [ cand
                                               | j <- [(0 :: Int)..]
                                               , let cand = mk_homeless_id ("_mvar#" ++ show j)
                                               , not (S.member cand avoidSet) ]
                                             -- (the hidden ones must not take a name
                                             -- of the instance head either)
                                             ++ [ i | i <- tmpVarIds, not (S.member i avoidSet) ]
                                 extraTypeVars = zipWith cTVarKind ownVarIds ks'
                                 ts = instanceArgs ++ extraTypeVars
                             in
                                                -- drop first argument because it is the dictionary
                                                -- which is not part of the class method type
                                                case (qualTypeToCQType (inst ts qt)) of
                                                  CQType ps (TAp (TAp (TCon arr) a) r) | isTConArrow arr -> CQType ps r
                                                  qt -> internalError("MakeSymTab.clsMethType 4" ++ ppReadable(i,c,qt))
                         [] -> -- either no type has a field by this name
                               -- or some type has a field by this name, just
                               -- not this type
                               bsErrorUnsafe errh
                                 [(getPosition i,
                                   ENotField (pfpString c) (pfpString i))]
                         _ -> -- this should not occur because there should
                              -- only be one FieldInfo entry for a given type
                              internalError("MakeSymTab.clsMethType: " ++
                                            "multiple FieldInfo entries: " ++
                                            ppReadable (i, c))
          where schemes = case findField r i of
                           Just fs -> [ sc | FieldInfo { fi_id = ty_id ,
                                                         fi_assump = (_ :>: sc) } <- fs,
                                             ty_id `qualEq` c ]
                           Nothing -> -- no type has a field by this name,
                                      -- let clsMethType error about it
                                      []
        altId (CLValue i cs me) = CLValueSign (CDef (mkUId i) (clsMethType i) cs) me
        altId (CLValueSign (CDef i qt cs) me) = CLValueSign (CDef (mkUId i) qt cs) me
        altId _ = internalError "MakeSymTab.convInst altId"
        mkf d = (i, CVar (mkUId i)) where i = getLName d
        sds = {-trace (ppReadable supsi)-} supsi
          where sups = super cls
                -- keep the position of the subclass contexts around
                (s_ids, s_preds) = unzip sups
                ats = tyConArgs t
                s_preds' = map mkinst s_preds
                supsi = map bnd (zip s_ids s_preds')
                vs = csig cls
                mkinst p =
                    -- This definition doesn't work because "quantify" throws
                    -- away elements of vs which are not in the base type
                    --   let mkgen = let Forall _ (_ :=> t) = quantify vs ([] :=> predToType p) in t
                    --   in  inst ats gen
                    let s = mkSubst (zip vs ats)
                    in  apSub s (predToType p)
                bnd (s_cls, t) =
                        let fid = typeclassId s_cls
                            pos = getPosition fid
                            tc0 = fromJustOrErr "convInst bnd: leftCon" (leftCon t)
                            tc  = if isTypeEqDictId tc0 then setIdPosition (getPosition tc0) idTypeEq else tc0
                            ts = tyConArgs t
                            cqt = CQType [CPred (CTypeclass tc) ts] noType
                        in  (setIdPosition pos (unQualId fid),
                             -- XXX Lennart's comment: hacky encoding of dict
                             -- XXX "tiExpr" looks for this construction
                             CHasType (anyExprAt (getPosition di)) cqt)
        body = Cletrec (map altId ds) (CStruct (Just True) c (map mkf ds ++ sds))
    in  (CValueSign (CDef (mkInstId mi t) qt [CClause [] [] body]))
convInst _ _ _ d = d

mkInstId :: Id -> CType -> Id
mkInstId mi t =
--    trace ("mkInstId " ++ ppReadable (mi,t, expandSyn t)) $
    mkQId (getPosition t) (getIdFString mi) (concatFString (intersperse fsTilde (map getIdFStringP (flat (expandSyn t)))))
  where flat (TVar (TyVar i _ _)) = [i]
        flat (TCon (TyCon i _ _)) = [i]
        flat (TCon (TyNum n _)) = [mkNumId n]
        flat (TCon (TyStr s _)) = [mkStrId s]
        flat (TAp t1 t2) = flat t1 ++ flat t2
        flat (TForall vs (CQType ps body)) =
            mk_homeless_id "forall" :
            [i | TyVar i _ _ <- vs] ++
            concat [c : concatMap flat ts | CPred (CTypeclass c) ts <- ps] ++
            flat body
        flat _ = internalError "MakeSymTab.mkInstId flat"

getCons :: Maybe Id -> Maybe Id -> SymTab -> CDefn -> [(Id, ConInfo)]
getCons mi src_pkg s data_decl@(Cdata { cd_internal_summands = summands }) =
    concat (zipWith3 getInfos summands origVtaIds [0..])
  where rt = cTApplys (cTCon i) (map cTVar (cd_type_vars data_decl))
        i = iKName (cd_name data_decl)
        n = genericLength summands
        tagSize = log2 $ maximum (map cis_tag_encoding summands) + 1
        origVtaIds = map cos_vta_ids (cd_original_summands data_decl) ++ repeat Nothing
        getInfos summand mVisIds m = map f_aux cns
          where cns = cis_names summand
                -- make one for each constructor name
                cti = ConTagInfo { conNo = m,
                                   numCon = n,
                                   conTag = cis_tag_encoding summand,
                                   tagSize = tagSize
                                 }
                f_aux cn = (assump_id, info)
                  where assump_id = qual mi cn
                        cqt = CQType [] (cis_arg_type summand `fn` rt)
                        (conVars, sc) = mustConvCQTypeWithVars s (cd_type_vars data_decl) cqt
                        idxMap = M.fromList [ (getTyVarId v, idx) | (idx, v) <- zip [0..] conVars ]
                        lookupPermIdx vid =
                            case M.lookup vid idxMap of
                              Just idx -> idx
                              Nothing  ->
                                internalError ("MakeSymTab.getCons: missing visible binder " ++
                                               ppReadable (cn, vid, conVars))
                        mVtaPerm = fmap (map lookupPermIdx) mVisIds
                        info = ConInfo { ci_id = qual mi i,
                                         ci_visible = cd_visible data_decl,
                                         ci_assump = assump_id :>: sc,
                                         ci_taginfo = cti,
                                         ci_pkg = src_pkg,
                                         ci_vta_perm = mVtaPerm
                                       }
getCons _ _ _ _ = []


-- With a declaration
--   struct S as = { f :: forall bs . C => t }
-- the real type should be
--   f :: forall as . S as -> forall bs . C => t
-- we encode this (a quantified CType, TForall, is only used for the
-- argument of ConcPoly in a derived Generic instance) as
--   f :: forall as bs . C => S as -> t
-- Bool in the result is whether struct is visible to the user.
getFields :: Maybe Id -> SymTab -> CDefn ->
             [(Id, Int, Assump, Bool, [IfcPragma], [CClause], Maybe CType, [Id])]
getFields mi s (Cstruct vis _ ik vs ifs fieldNames) =
  let
      -- In "getMethods", the class is turned into a new context.
      -- Here, the struct is turned into a new argument:
      at = cTApplys (cTCon i) (map cTVar vs)
      i = iKName ik
      n = genericLength vs

      -- Order the struct type variables first, followed by the field's own
      -- user base-type variables, user proviso-only variables, and trailing
      -- compiler-synthesized variables.
      quantifyWithStructArgument ps at t =
          let qt = ps :=> (at `fn` t)
          in  quantifyWithHeader vs (tv qt) qt

      generatorf :: CField ->
                  (Id, Int, Assump, Bool, [IfcPragma], [CClause], Maybe CType, [Id])
      generatorf field@(CField { cf_type = CQType ps t }) =
          -- We re-implement "mustConvCQType" on cqt in steps here,
          -- because the cqt could have contexts whose type variables
          -- will be ordered before those of "at" if we just called
          -- "mustConvCQType" as is.
          case (convCQType s (CQType ps (at `fn` t))) of
              Left msg ->
                  internalError ("MakeSymTab.getFields:\n" ++ ppReadable msg)
              Right (ps' :=> TAp (TAp arr at') t') | arr == tArrow ->
                  let (orderedVars, fieldSc) = quantifyWithStructArgument ps' at' t'
                  in  (qual mi i,
                       n,
                       qual mi (cf_name field) :>: fieldSc,
                       vis,
                       fromMaybe [] (cf_pragmas field),
                       cf_default field,
                       cf_orig_type field,
                       map getTyVarId orderedVars
                      )
              qt ->
                  internalError ("MakeSymTab.getFields: " ++
                                 "converted type changed form:\n" ++
                                 ppReadable qt)
  in  -- traces ("getFields: " ++ ppReadable fieldNames ++ "\nn2: " ) $
      map generatorf ifs

getFields mi s (Cclass _ ps ik vs _ _ ifs) =
        let cls = mustFindClass s i
            i = CTypeclass (iKName ik)
            zfunc :: (CTypeclass,Pred) -> CPred -> CField
            zfunc (f,_) (CPred (CTypeclass c) ts) =
                CField { cf_name = typeclassId f, cf_pragmas = Nothing,
                         cf_type = CQType [] (cTApplys (cTCon c) ts),
                         cf_default = [],
                         cf_orig_type = Nothing }
            sifs = zipWith zfunc (super cls) ps
        in  getFields mi s (Cstruct True SClass ik vs (ifs ++ sifs) [])

getFields _ _ _ = []



-- For a method of a class, this first produces the type signature with
-- a new first context for the typeclass of which the method is a member:
--     CQType (CPred i (map cTVar vs):ps) t
-- And then it uses mustConvCQType to convert that into a type which
-- first takes in all the type variables (and those of the typeclass
-- will be first) and then takes in the dictionaries for each context.
getMethods :: Maybe Id -> SymTab -> CDefn -> [Assump]
getMethods mi s (Cclass _ _ ik vs _ _ ifs) =
        let f (CField { cf_name = fi, cf_type = CQType ps t }) =
                qual mi fi :>:
                     mustConvCQType s vs (CQType (CPred (CTypeclass i) (map cTVar vs):ps) t)
            i = iKName ik
        in  map f ifs
getMethods _ _ _ = []

getTopVars :: SymTab -> Maybe Id -> Maybe Id -> [CDefn] -> Either EMsgs [(Id, VarInfo)]
getTopVars r mi src_pkg ds = do
    -- if we want to deprecate top-level types, then this would need to
    -- be lifted out of this function and into "mkSymTab" and "addImpSyms"
    let isDeprecated = makeDeprecatedLookup ds
    let (errs, ass) = partitionEithers $ map (chkTopDef r mi src_pkg isDeprecated) ds
    if null errs then
      return (concat ass)
     else
      throwError (EMsgs errs)

chkTopDef :: SymTab -> Maybe Id -> Maybe Id -> (Id -> Maybe String) -> CDefn -> Either EMsg [(Id, VarInfo)]
chkTopDef r mi src_pkg isDep (Cprimitive i ct) = do
    sc <- mkPrimSchemeWithSymTab r ct
    let i' = qual mi i
    return [(i', VarInfo VarPrim (i' :>: sc) (isDep i) src_pkg)]
chkTopDef r mi src_pkg isDep (CIValueSign i ct) = do
    sc <- mkSchemeWithSymTab r ct
    return [(i, VarInfo VarDefn (i :>: sc) (isDep i) src_pkg)]
chkTopDef r mi src_pkg isDep (Cforeign i qt on ops ni) = do
    sc <- mkSchemeWithSymTab r qt
    let Forall _ (_ :=> t) = sc
        name = case on of
                Just s -> s
                Nothing -> getIdString i
        -- We accept functions whose arguments are bits/string and whose
        -- return result is either bits/string or is a
        -- primitive action/actionvalue
        isGoodResult :: CType -> Bool
        isGoodResult t = (isTypeBit t) || (isTypeString t) ||
                         (isTypeActionValue_ t) || (isTypePrimAction t)

        isGoodArg :: CType -> Bool
        isGoodArg t = (isTypeBit t) || (isTypeString t)

        isGoodType :: CType -> Bool
        isGoodType t = let (args, res) = getArrows t
                       in  (all isGoodArg args) && (isGoodResult res)

    let i' = qual mi i
    -- This check is skipped for noinline-created foreign functions, since their type is
    -- determined by the WrapField type class, and a bad foreign type will raise an error in typecheck.
    if ni || isGoodType (expandSyn t) then
        return [(i', VarInfo (VarForg name ops) (i' :>: sc) (isDep i) src_pkg)]
     else
        throwError (getPosition i, EForeignNotBit (pfpString i) (pfpString t))
chkTopDef r mi src_pkg isDep (CValueSign (CDef v t _)) = do
            sc <- mkSchemeWithSymTab r t
            let v' = qual mi v
            return [(v', VarInfo VarDefn (v' :>: sc) (isDep v) src_pkg)]
chkTopDef r mi src_pkg isDep (CValueSign d@(CDefT {})) =
            -- we know that typechecking has not happened yet
            internalError ("getTopVars: " ++ ppReadable d)
chkTopDef _ _ _ _ _ = return []

mkPrimSchemeWithSymTab :: SymTab -> CQType -> Either EMsg Scheme
mkPrimSchemeWithSymTab s cqt =
   case convCQType s cqt of
      Left emsg -> Left emsg
      Right qt -> Right (quantifyPrimitive qt)

mkSchemeWithSymTab :: SymTab -> CQType -> Either EMsg Scheme
mkSchemeWithSymTab s cqt =
   case convCQType s cqt of
      Left emsg -> Left emsg
      Right qt -> Right (snd (quantifyWithHeader [] (tv qt) qt))

mustConvCQType :: SymTab -> [Id] -> CQType -> Scheme
mustConvCQType r hdrIds cqt = snd (mustConvCQTypeWithVars r hdrIds cqt)

mustConvCQTypeWithVars :: SymTab -> [Id] -> CQType -> ([TyVar], Scheme)
mustConvCQTypeWithVars r hdrIds cqt =
    case convCQType r cqt of
    Right qt -> quantifyWithHeader hdrIds (tv qt) qt
    Left msg -> internalError ("mustConvCQType:\n" ++ ppReadable msg)

mkTypeSyms :: ErrorHandle
           -> (Id -> [Id]) -> Maybe Id -> Maybe Id -> M.Map Id Kind -> [CDefn] -> QInsts
           -> SymTab -> (SymTab, [EMsg])
mkTypeSyms errh mkQuals maybePackageName src_pkg iks defs qts s =
    let importedTypeInfos = concatMap (getTI errh maybePackageName src_pkg r iks) defs
        (cls, errss) =
            unzip $
              [ getCls errh maybePackageName src_pkg iks r incoh ps ik vs fds ats ifs qts
                    | Cclass  incoh ps ik vs fds ats ifs <- defs ] ++
              [ getCls errh maybePackageName src_pkg iks r incoh ps ik vs fds ats []  qts
                    | CIclass incoh ps ik vs fds ats _   <- defs ]
        r = addClasses mkQuals (addTypes mkQuals s importedTypeInfos) cls
    in  (r, concat errss)

getTI :: ErrorHandle -> Maybe Id -> Maybe Id -> SymTab -> M.Map Id Kind -> CDefn -> [(Id, TypeInfo)]
getTI errh mi src_pkg r iks (Ctype ik vs ct) = [(i, TypeInfo (Just i) k vs (TItype n ct') src_pkg)]
  where i = qual mi (iKName ik)
        k = getK iks ik
        n = genericLength vs
        ks = getNK n k
        ct' = case convCTypeAssumps r (zip vs ks) ct of
              Left msg -> bsErrorUnsafe errh [msg]
              Right t -> apSub (mkSubst (zip (zipWith tVarKind vs ks) (zipWith TGen (map getPosition vs) [0..]))) t
getTI _ mi src_pkg _ iks data_decl@(Cdata {}) =
    -- use getCISName so TIdata only contains the primary constructor names
    [(i, TypeInfo (Just i) k vs ti src_pkg)]
  where i = qual mi (iKName (cd_name data_decl))
        k = getK iks (cd_name data_decl)
        vs = cd_type_vars data_decl
        ti = TIdata { tidata_cons = (map getCISName (cd_internal_summands data_decl))
                    , tidata_enum = (isEnum (cd_original_summands data_decl))
                    }
getTI _ mi src_pkg _ iks (Cstruct _ ss ik vs fs _) =
    [(i, TypeInfo (Just i) (getK iks ik) vs (TIstruct ss (map cf_name fs)) src_pkg)]
  where i = qual mi (iKName ik)
getTI errh mi src_pkg _ iks (Cclass _ ps ik vs fds ats fs) =
    checkATFParams errh (iKName ik) vs fds ats `seq`
    (i, TypeInfo (Just i) k vs ti src_pkg) : mkATFTIs mi src_pkg i vs ks ats
  where i = qual mi (iKName ik)
        k = getK iks ik
        ks = getArgKinds k
        ti = TIstruct SClass
                 (map cf_name fs ++
                  map (\ (CPred (CTypeclass i) _) -> i) ps) -- XXX super
getTI _ mi src_pkg _ iks (CItype ik vs _) =
    [(i, TypeInfo (Just i) (getK iks ik) vs TIabstract src_pkg)]
  where i = qual mi (iKName ik)
getTI _ mi src_pkg _ iks (CIclass _ ps ik vs _ ats _) =
    (i, TypeInfo (Just i) k vs ti src_pkg) : mkATFTIs mi src_pkg i vs ks ats
  where i = qual mi (iKName ik)
        k = getK iks ik
        ks = getArgKinds k
        ti = TIstruct SClass (map (\ (CPred (CTypeclass i) _) -> i) ps)
getTI _ mi src_pkg _ iks (CprimType ik) =
    [(i, TypeInfo (Just i) (getK iks ik) vs TIabstract src_pkg)]
  where i = qual mi (iKName ik)
        -- the CSyntax doesn't provide type var names
        vs = []
getTI _ _ _ _ _ _ = []

-- Validate that all ATF parameters and RHS are class type variables,
-- that there are no duplicates, and that the RHS is determined by
-- the parameters via at least one functional dependency.
checkATFParams :: ErrorHandle -> Id -> [Id] -> CFunDeps -> [CAssocDepFun] -> ()
checkATFParams errh className vs fds ats =
    if null errs then () else bsErrorUnsafe errh errs
  where
    vs_set = S.fromList vs
    paramErrs = [ (getPosition ca_name,
                EATFDeclParamMismatch (pfpString className)
                  (pfpString ca_name) (map pfpString vs) (pfpString badV))
             | CAssocDepFun ca_name ca_params ca_rhs <- ats
             , badV <-
                 -- Check params are class type variables
                 [ p | p <- ca_params, not (S.member p vs_set) ] ++
                 -- Check RHS is a class type variable
                 [ ca_rhs | not (S.member ca_rhs vs_set) ]
             ]
    dupErrs = [ (getPosition ca_name,
                EATFDeclDuplicateParam (pfpString ca_name) (pfpString p))
             | CAssocDepFun ca_name ca_params _ <- ats
             , p <- findDups ca_params
             ]
    findDups [] = []
    findDups (x:xs) | x `elem` xs = [x]
                    | otherwise    = findDups xs
    paramIsResultErrs = [ (getPosition ca_name,
                EATFDeclParamIsResult (pfpString ca_name) (pfpString ca_rhs))
             | CAssocDepFun ca_name ca_params ca_rhs <- ats
             , ca_rhs `elem` ca_params
             ]
    -- Check that the RHS is determined by the params via at least one fundep
    fundepErrs = [ (getPosition ca_name,
                EATFResultNotDetermined (pfpString ca_name)
                  (pfpString ca_rhs) (map pfpString ca_params))
             | CAssocDepFun ca_name ca_params ca_rhs <- ats
             , let param_set = S.fromList ca_params
                   -- Check: exists a fundep (srcs, tgts) where
                   -- all srcs are in param_set and ca_rhs is in tgts
                   isDetermined = any (\(srcs, tgts) ->
                       all (`S.member` param_set) srcs &&
                       ca_rhs `elem` tgts) fds
             , not isDetermined
             ]
    tvErrs = paramErrs ++ dupErrs ++ paramIsResultErrs
    errs = if null tvErrs then fundepErrs else tvErrs

-- Build TypeInfo entries for associated type functions in a class.
-- Shared between Cclass and CIclass cases of getTI.
mkATFTIs :: Maybe Id -> Maybe Id -> Id -> [Id] -> [Kind] -> [CAssocDepFun] -> [(Id, TypeInfo)]
mkATFTIs mi src_pkg classId vs ks ats =
    [ (atf_i, TypeInfo (Just atf_i) atf_k ca_params
        (TIatf { atf_class_id   = classId
               , atf_param_idxs = p_idxs
               , atf_target_idx = t_idx }) src_pkg)
    | CAssocDepFun ca_name ca_params ca_rhs <- ats
    , let param_ks = [ M.findWithDefault KStar p vs_kind_map | p <- ca_params ]
          result_k = M.findWithDefault KStar ca_rhs vs_kind_map
          atf_k    = foldr Kfun result_k param_ks
          atf_i    = qual mi ca_name
          p_idxs   = [ get_idx p | p <- ca_params ]
          t_idx    = get_idx ca_rhs
    ]
  where vs_kind_map = M.fromList (zip vs ks)
        vs_idx_map  = M.fromList (zip vs [0..])
        get_idx v = fromJustOrErr
          ("mkATFTIs: variable " ++ ppReadable v ++
           " not found in class " ++ ppReadable classId)
          (M.lookup v vs_idx_map)

qual :: Maybe Id -> Id -> Id
qual Nothing i = i
qual (Just mi) i = qualId mi i

getK :: M.Map Id Kind -> IdK -> Kind
getK iks ik =
    case M.lookup (iKName ik) iks of
    Just k -> k
    Nothing ->
        case ik of
        IdKind _ k -> k
        _ -> internalError ("getK " ++ ppReadable iks ++ show ik)

-- Legacy O(n^2) instance ordering + overlap check (used when -legacy-inst-index).
-- Exempt auto-derived classes (e.g. Generic) from overlap checking for
-- performance; sort remaining instances most-specific-first via tsort.
getQInstsLegacy :: Id -> [[Bool]] -> QInsts -> (QInsts, [EMsg])
getQInstsLegacy ci _ qts
  | ci `elem` autoderivedClasses =
    ([ qi | qi@(QInst _ ( _ :=> t)) <- qts, leftCon t == Just ci ], [])
getQInstsLegacy ci bss qts = (cls_qts', errs)
  where cls_qts  = [ qi | qi@(QInst _ ( _ :=> t)) <- qts, leftCon t == Just ci ]
        cls_qt_g = [ (qi, lt_qis) | qi <- cls_qts,
                                    let more_specific qi' = cmpQInsts bss qi' qi == Right (Just LT),
                                    let lt_qis = filter more_specific cls_qts ]
        cls_qts' = case (tsort cls_qt_g) of
                     Left cycles -> internalError ("getQInsts cycles? " ++
                                                   ppReadable (cycles, cls_qt_g))
                     Right sorted -> sorted
        chk_pairs = uniquePairs cls_qts
        errs = fst $ partitionEithers $ map (uncurry (cmpQInsts bss)) chk_pairs

getQInsts :: Id -> QInsts -> QInsts
-- Filter instances to those belonging to class ci.
-- Overlap checking is integrated into buildInstIndex.
getQInsts ci qts = [ qi | qi@(QInst _ (_ :=> t)) <- qts, leftCon t == Just ci ]

doInst :: Maybe Id -> SymTab -> Class -> QInst -> Inst
doInst currentPkg r c (QInst mi p@(ps :=> t)) =
        let args (TAp f a) = args f ++ [a]
            args _ = []
            (vs, _) = quantifyWithHeader [] (tv p) p
            i = setIdPosition (getPosition t) $ mkInstId mi t
            r = CTApply (CVar i) (map TVar vs)
            -- If the instance is from the current package, use Nothing
            -- Otherwise use Just mi to track the source package
            pkg_src = if Just mi == currentPkg then Nothing else Just mi
        in  mkInst r (ps :=> IsIn c (args t)) pkg_src

-- The list bss is used for determining whether a predicate is
-- satisfied by some instance, by matching against the False
-- entries and then unifying with the True entries.  Thus, a
-- list of all False is needed when there are no fundeps.
genBss :: [Id] -> CFunDeps -> [[Bool]]
genBss vs []  = [ replicate (length vs) False ]
genBss vs fds = [ map (`elem` rs) vs | (_, rs) <- fds ]

-- Check for overlap errors using the shared instance trie.
-- Variable positions in the instance key become Free in the probe query
-- so cross-branch overlaps are correctly found.  j > i avoids self-comparison
-- and processes each unordered pair only once, in the canonical (low, high)
-- direction that the memo table (see getCls) stores.
overlapErrors :: (Int -> Int -> Either EMsg (Maybe Ordering)) ->
                 [(Int, QInst, Inst)] -> PredTrie (Int, QInst, Inst) -> [EMsg]
overlapErrors pairCmp tagged trie = nub errs
  where
    probeQuery (_, _, Inst _ _ (_ :=> p) _) = overlapProbeQuery p
    errs = [ e | item@(i, _, _) <- tagged
               , (j, _, _)      <- lookupPredTrie (probeQuery item) trie
               , j > i
               , Left e         <- [pairCmp i j] ]

-- ---------------

getCls :: ErrorHandle -> Maybe Id -> Maybe Id -> M.Map Id Kind -> SymTab ->
          -- class components
          Maybe Bool -> [CPred] -> IdK -> [Id] -> CFunDeps -> [CAssocDepFun] ->
          CFields ->
          QInsts -> (Class, [EMsg])
getCls errh mi src_pkg iks r incoh ps ik vs fds ats ifs qts =
    let k = getK iks ik
        i = iKName ik
        ks = getNK (genericLength vs) k
        tvs = zipWith tVarKind vs ks
        conv ct = case convCTypeAssumps r (zip vs ks) ct of
                  Left msg -> bsErrorUnsafe errh [msg]
                  Right t -> t
        bss = genBss vs fds
        mkFunDep2 as bs v = if (elem v as) then (Just False)
                            else if (elem v bs) then (Just True)
                            else Nothing
        -- XXX this isn't really meaningful now that fundeps must be full
        -- XXX only being retained in case we change our mind
        -- The list bss2 is used to propagate fundeps for predicates
        -- which are not yet satisfied by an instance.  In this case,
        -- a list of all False leads to useless work.
        bss2 = [ map (mkFunDep2 rs1 rs2) vs | (rs1, rs2) <- fds ]
        qi = qual mi i
        vs_kind_map = M.fromList (zip vs ks)
        vs_idx_map  = M.fromList (zip vs [0 :: Int ..])
        atf_infos =
          [ (TyCon atf_i (Just atf_k)
                 (TIatf { atf_class_id   = qi
                        , atf_param_idxs = p_idxs
                        , atf_target_idx = t_idx }),
             p_idxs, t_idx)
          | CAssocDepFun ca_name ca_params ca_rhs <- ats
          , let param_ks = [ M.findWithDefault KStar p vs_kind_map | p <- ca_params ]
                result_k = M.findWithDefault KStar ca_rhs vs_kind_map
                atf_k    = foldr Kfun result_k param_ks
                atf_i    = qual mi ca_name
                p_idxs   = [ get_idx p | p <- ca_params ]
                t_idx    = get_idx ca_rhs
          ]
        get_idx v = fromJustOrErr
          ("getTI CIclass: variable " ++ ppReadable v ++
           " not found in class " ++ ppReadable qi)
          (M.lookup v vs_idx_map)
        mkClass genInsts' getInsts' =
          let cls = Class {
            name = CTypeclass qi,
            csig = tvs,
            super = [ (c', fixTypeEqPred r (IsIn (mustFindClass r c') (map conv ts)))
                    | CPred c' ts <- ps ],
            genInsts  = genInsts',
            getInsts  = getInsts',
            tyConOf = TyCon qi (Just k)
                      (TIstruct SClass (map cf_name ifs ++
                                        map (\ (CPred (CTypeclass i) _) -> i) ps)),
            funDeps = bss,
            funDeps2 = bss2,
            inputPositions = pureInputPositions bss (length tvs),
            allowIncoherent = incoh,
            isComm = False,
            pkg_src = src_pkg,
            assocTypes = atf_infos,
            cs_sound_fds_strict = computeSoundFDRows False cls,
            cs_sound_fds_incoh  = computeSoundFDRows True cls
          }
          in cls
    in if useLegacyInstIndex
       then let (qinsts, errs) = getQInstsLegacy qi bss qts
                all_insts = map (doInst mi r c) qinsts
                c = mkClass (\ _ _ _ -> all_insts) all_insts
            in (c, errs)
       else let qinsts    = getQInsts qi qts
                all_insts = map (doInst mi r c) qinsts
                -- Single trie over (index, QInst, Inst) triples, shared between
                -- genInsts lookups and overlap checking.  The index provides
                -- identity for the overlap self-check; QInst is needed by
                -- cmpQInsts; Inst is what genInsts returns.
                tagged = zip3 [0 :: Int ..] qinsts all_insts
                -- Pairwise instance comparisons, memoized in a lazy Map
                -- keyed on the canonical (low, high) index pair, so that
                -- the overlap check and the leaf sort below each force a
                -- given pair's cmpQInsts at most once between them.
                -- (cmpQInsts freshens type variables before comparing, so
                -- specificity is correctly detected even when instances
                -- share variable names.)
                cmpMemo = M.fromList
                    [ ((i, j), cmpQInsts bss qi qj)
                      | ((i, qi, _) : rest) <- tails tagged
                      , (j, qj, _) <- rest ]
                pairCmp i j
                  | i == j = internalError "MakeSymTab.getCls: pairCmp i i"
                  | i < j = find_cmp (i, j)
                  | otherwise = fmap (fmap flipOrd) (find_cmp (j, i))
                  where find_cmp k = fromJustOrErr "MakeSymTab.getCls: pairCmp"
                                         (M.lookup k cmpMemo)
                        flipOrd LT = GT
                        flipOrd GT = LT
                        flipOrd EQ = EQ
                -- Order each trie leaf most-specific-first.  cmpQInsts
                -- yields only a partial order: non-overlapping instances
                -- are incomparable.  A comparison sort is not sound for a
                -- partial order — an incomparable instance between two
                -- comparable ones can keep the sort from ever comparing
                -- them, leaving a less-specific instance ahead of a
                -- strictly-more-specific one (which byInst would then
                -- select, with no incoherence flagged).  So topologically
                -- sort the strict specificity edges, as getQInstsLegacy
                -- does for the whole instance list.  Instances share a
                -- leaf only when they agree on the head constructor at
                -- every pure-input position, and the leaf's pairs have
                -- already been compared by the overlap check, so this
                -- costs no additional cmpQInsts calls.
                sortLeaf items@(_:_:_) =
                    let g = [ (i, [ j | (j, _, _) <- items, i /= j,
                                        pairCmp j i == Right (Just LT) ])
                            | (i, _, _) <- items ]
                        im = M.fromList [ (idx, item) | item@(idx, _, _) <- items ]
                    in  case tsort g of
                          Right is ->
                              [ map_lookupOrErr
                                    ("MakeSymTab.sortLeaf: tsort returned " ++
                                     "an index not in the leaf: " ++ show i)
                                    i im
                              | i <- is ]
                          Left cycles ->
                              internalError ("MakeSymTab.sortLeaf cycles? " ++
                                             ppReadable cycles)
                sortLeaf items = items
                trie   = buildPredTrie sortLeaf
                             (\(_, _, Inst _ _ (_ :=> p) _) -> p) tagged
                errs   = overlapErrors pairCmp tagged trie
                -- S.empty suppresses Bound: for overlapping classes like
                -- AppendTuple''/Has_tpl_n, a non-matching concrete instance
                -- must be visible to trigger the incoherent path in
                -- sat/satisfyX and propagate fd_subst correctly.  Using
                -- Bound would hide those instances and produce T0029 errors.
                c = mkClass (\ _ _ p ->
                                 [ inst | (_, _, inst) <- lookupPredTrie (predQuery S.empty p) trie ])
                            all_insts
            in (c, errs)

-- ---------------

trCType :: SymTab -> [(Id, Kind)] -> CType -> K.KI (Type, Kind)
trCType r as ct = do
        --trace ("trCType " ++ ppReadable ct) $
        (t', k) <- trCType' r as ct
        chkTAp t'
        return (t', k)

{- Unused:
isTypish :: TISort -> Bool
isTypish (TIstruct SClass _) = False
isTypish _ = True
-}

trCType' :: SymTab -> [(Id, Kind)] -> CType -> K.KI (Type, Kind)
trCType' r as (TVar (TyVar i n _)) =
    case lookup i as of
    Just k -> return $ (TVar (TyVar i n k), k)
    Nothing -> --trace ("trCTypeN "++ ppReadable(i,as)) $
        K.err (getPosition i, EUnboundTyVar (pfpString i))

trCType' r as t@(TCon (TyNum _ _)) = return (t, KNum)
trCType' r as t@(TCon (TyStr _ _)) = return (t, KStr)
trCType' r as (TCon (TyCon i mk _))
    | isTypeEqDictId i = do
        let pos = getPosition i
        k <- case mk of
               Just k0 -> return k0
               Nothing -> do kv <- K.newKVar Nothing; return (Kfun kv (Kfun kv KStar))
        return (TCon (TyCon (setIdPosition pos idTypeEq) (Just k) (TIstruct SClass [])), k)
trCType' r as (TCon (TyCon i _ _)) =
    let pos = getPosition i in
    case findType r i of
    Just (TypeInfo (Just i') _ _ ti _) | i' == idTypeEq -> do
        kv <- K.newKVar Nothing
        let k = Kfun kv (Kfun kv KStar)
        return (TCon (TyCon (setIdPosition pos i') (Just k) ti), k)
    -- Disable check if it really is a type for now (was | isTypish ti).
    Just (TypeInfo (Just i') k _ ti _) -> return $ (TCon (TyCon (setIdPosition pos i') (Just k) ti), k)
    Just (TypeInfo Nothing k _ ti _) ->
        internalError("trCTypeN: unexpected numeric type: " ++ ppReadable i)
    _ -> K.err (pos, EUnboundTyCon (pfpString i))
trCType' r as ct@(TAp f a) = do
    (f', fk) <- trCType' r as f
    (a', ak) <- trCType' r as a
    v <- K.unifyFunc f fk a ak
    let t' = TAp f' a'
    return $ (t', v)
trCType' r as (TForall vs (CQType ps body)) = do
    let as' = [(i, k) | TyVar i _ k <- vs] ++ as
        trForallPred (CPred c ts) = do
            c' <- findClass r c
            ks <- if name c' == CTypeclass idTypeEq
                  then do kv <- K.newKVar Nothing
                          return [kv, kv]
                  else return (map kind (csig c'))
            when (length ks /= length ts) $
                K.err (getPosition c, EKindArg (pfpString $ typeclassId c))
            ts' <- mapM (\(t, k_exp) -> do
                            (t', k_inf) <- trCType r as' t
                            K.unifyType t k_inf k_exp
                            return t')
                        (zip ts ks)
            return (CPred (name c') ts')
    ps' <- mapM trForallPred ps
    (body', bk) <- trCType r as' body
    K.unifyType body bk KStar
    return (TForall vs (CQType ps' body'), KStar)
trCType' _ _ t@(TGen _ _) = return (t, KStar)
trCType' _ _ t@(TDefMonad _) = internalError "trCTypeN: TDefMonad"

-- Check type synonym applications in the input type.
-- The tricky thing is that we have to expand synonyms before checking
-- to implement LiberalTypeSynonyms correctly.
chkTAp :: Type -> K.KI ()
chkTAp = uncurry (chkTAp' [])  . splitTAp
  where -- f and as should be the outputs of splitTAp, so there should be no remaining TAps
        chkTAp' _ f@(TAp _ _) as = internalError $ "chkTAp' unexpected TAp: " ++ ppReadable (f, as)
        chkTAp' syns (TCon (TyCon i _ (TItype n t))) as
          | i `elem` syns = K.err (getPosition syns, ETypeSynRecursive (map pfpString syns))
          | let numArgs = genericLength as,
            numArgs < n = K.err (getPosition i, EPartialTypeApp (pfpString i) n numArgs)
          | otherwise = let (as1, as2) = genericSplitAt n as
                            t' = setTypePosition (getIdPosition i) t
                            (f', as') = splitTAp $ inst as1 t'
                        in chkTAp' (i:syns) f' (as' ++ as2)
        chkTAp' _ (TForall _ (CQType ps body)) as = do
          _ <- mapM chkTAp [arg | CPred _ ts <- ps, arg <- ts]
          chkTAp body
          _ <- mapM chkTAp as
          return ()
        chkTAp' _ f as = do
          -- f does not contain a TAp or a synonym TCon, so there is nothing to check there,
          -- but the arguments are unchecked.
          _ <- mapM chkTAp as
          return ()

-- -----

convCQType :: SymTab -> CQType -> Either EMsg (Qual Type)
convCQType r ct =
        --trace ("convCQType " ++ ppReadable ct) $
        convCQTypeVars r (tv ct) ct

convCQTypeWithAssumps :: SymTab -> [(Id, Kind)] -> CQType ->
                         Either EMsg (Qual Type)
convCQTypeWithAssumps r as ct =
    let tvs = tv ct
        adjKind tv@(TyVar i n k) = case (lookup i as) of
                                     Nothing -> tv
                                     Just k' -> TyVar i n k'
        tvs' = map adjKind tvs
    in  convCQTypeVars r tvs' ct

convCQTypeVars :: SymTab -> [TyVar] -> CQType -> Either EMsg (Qual Type)
convCQTypeVars r tvs (CQType ps ct) = K.run $ do
    as <- mkTyVarAssumps tvs
    -- convert the preds, first
    -- (this way, we collect the kind info from the preds first)
    let trPred :: CPred -> K.KI (Class, [Type])
        trPred (CPred c ts) = do
            -- Lookup the kinds of the predicate's arguments
            c' <- findClass r c
            ks <- if name c' == CTypeclass idTypeEq
                  then do kv <- K.newKVar Nothing
                          return [kv, kv]
                  else return (map kind (csig c'))
            when (length ks /= length ts) $
                K.err (getPosition c, EKindArg (pfpString $ typeclassId c))
            -- given an argument and it's expected type, convert the type
            -- (unifying the inferred type with the expected type)
            let trPredArg (t, k_expected) = do
                    (t', k_inferred) <- trCType r as t
                    K.unifyType t k_inferred k_expected
                    return t'
            ts' <- mapM trPredArg (zip ts ks)
            return (c', ts')
    ps' <- mapM trPred ps
    -- now convert the base type, unifying with Star
    -- (reporting any kind errors, with what we now know from the preds)
    (ct', k) <- trCType r as ct
    K.unifyType ct k KStar
    -- now put it all together
    s <- K.getKSubst
    let ps'' = [ fixTypeEqPred r (IsIn c (map (fixTypeEqType r . groundT s) ts))
               | (c, ts) <- ps' ]
--    trace ("conv: " ++ show (vs, ground s t)) $ return ()
    return (map (mkPredWithPositions []) ps'' :=> fixTypeEqType r (groundT s ct'))

-- -----

convCType :: SymTab -> CType -> Either EMsg Type
convCType r ct = convCTypeVars r (tv ct) ct

convCTypeVars :: SymTab -> [TyVar] -> CType -> Either EMsg Type
convCTypeVars r tvs ct = K.run $ do
    as <- mkTyVarAssumps tvs
    (ct', _) <- trCType r as ct
    s <- K.getKSubst
    return (fixTypeEqType r (groundT s ct'))

convCTypeAssumps :: SymTab -> [(Id, Kind)] -> CType -> Either EMsg Type
convCTypeAssumps r as ct = K.run $ do
    (ct', _) <- trCType r as ct
    s <- K.getKSubst
    return (fixTypeEqType r (groundT s ct'))

convCTypeWithKind :: SymTab -> [(Id, Kind)] -> [Id] -> Kind -> CType -> Either EMsg Type
convCTypeWithKind r bvAssumps wildIds kExpected ct = K.run $ do
    wAs <- mapM (\wid -> do kv <- K.newKVar (Just wid); return (wid, kv)) wildIds
    (ct', kInferred) <- trCType r (bvAssumps ++ wAs) ct
    K.unifyType ct kInferred kExpected
    s <- K.getKSubst
    return (fixTypeEqType r (groundT s ct'))

-- -----

mkTyVarAssumps :: [TyVar] -> K.KI [(Id, Kind)]
mkTyVarAssumps tvs = do
    let (nokind_tvs, kind_tvs) = partition (isKVar . kind) tvs
    let known_kinds = [ (getTyVarId tv, kind tv) | tv <- kind_tvs ]
    new_as <- mapM (\ tv -> do v <- K.newKVar (Just (getTyVarId tv)); return (getTyVarId tv, v) )
                   nokind_tvs
    let as = known_kinds ++ new_as
    return as

-- ---------------

findClass :: SymTab -> CTypeclass -> K.KI Class
findClass r i = do
    case findSClass r i of
     Just cl -> return cl
     Nothing -> K.err (getPosition i, EUnboundClCon (pfpString $ typeclassId i))

mapListC :: (a -> Changed a) -> [a] -> Changed [a]
mapListC _ [] = Unchanged
mapListC f (x : xs) = changed2 (:) x xs (f x) (mapListC f xs)

-- Turn free kind variables into *, preserving sharing when kinds are unchanged.
groundT :: K.KSubst -> Type -> Type
groundT s = changedOrId (groundTC s)

groundTC :: K.KSubst -> Type -> Changed Type
groundTC s (TVar (TyVar i n k)) =
    let k' = K.groundK (K.apKSu s k)
    in  if k' == k then Unchanged else Changed (TVar (TyVar i n k'))
groundTC s (TCon (TyCon i (Just k) ti)) =
    let k' = K.groundK (K.apKSu s k)
    in  if k' == k then Unchanged else Changed (TCon (TyCon i (Just k') ti))
groundTC _ (TCon _) = Unchanged
groundTC s (TAp l r) = changed2 TAp l r (groundTC s l) (groundTC s r)
groundTC s (TForall vs (CQType ps body)) =
    let groundTV (TyVar i n k) =
            let k' = K.groundK (K.apKSu s k)
            in  if k' == k then Unchanged else Changed (TyVar i n k')
        groundCP (CPred c ts) =
            case mapListC (groundTC s) ts of
              Unchanged -> Unchanged
              Changed ts' -> Changed (CPred c ts')
        vsC   = mapListC groundTV vs
        psC   = mapListC groundCP ps
        bodyC = groundTC s body
    in  changed3 (\vs' ps' body' -> TForall vs' (CQType ps' body'))
                 vs ps body vsC psC bodyC
groundTC _ _ = internalError "MakeSymTab.groundT"

-- Specialize grounded Prelude.TypeEq predicates to NumEq at kind # and to the
-- kind-indexed TypeEq class at all other kinds.
fixTypeEqPred :: SymTab -> Pred -> Pred
fixTypeEqPred r (IsIn c ts@[t1, _])
    | name c == CTypeclass idTypeEq =
        case kind t1 of
          KNum -> IsIn (mustFindClass r (CTypeclass idNumEq)) ts
          k    -> IsIn (clsTypeEq r k) ts
fixTypeEqPred _ p = p

fixTypeEqType :: SymTab -> Type -> Type
fixTypeEqType r = changedOrId (fixTypeEqTypeC r)

fixTypeEqTypeC :: SymTab -> Type -> Changed Type
fixTypeEqTypeC r (TAp (TAp (TCon (TyCon i _ _)) t1) t2)
    | i == idTypeEq =
        let t1' = changedOr t1 (fixTypeEqTypeC r t1)
            t2' = changedOr t2 (fixTypeEqTypeC r t2)
            pos = getPosition i
            setPos (TyCon d mk s) = TyCon (setIdPosition pos d) mk s
            setPos tc = tc
            tc' = case kind t1' of
                    KNum -> setPos (tyConOf (mustFindClass r (CTypeclass idNumEq)))
                    k    -> setPos (tyConOf (clsTypeEq r k))
        in  Changed (TAp (TAp (TCon tc') t1') t2')
fixTypeEqTypeC r (TCon (TyCon i (Just (Kfun k1 (Kfun _ KStar))) _))
    | i == idTypeEq =
        let pos = getPosition i
            setPos (TyCon d mk s) = TyCon (setIdPosition pos d) mk s
            setPos tc = tc
            tc' = case k1 of
                    KNum -> setPos (tyConOf (mustFindClass r (CTypeclass idNumEq)))
                    k    -> setPos (tyConOf (clsTypeEq r k))
        in  Changed (TCon tc')
fixTypeEqTypeC r (TAp l a) =
    changed2 TAp l a (fixTypeEqTypeC r l) (fixTypeEqTypeC r a)
fixTypeEqTypeC r (TForall vs (CQType ps body)) =
    let fixCP p@(CPred c ts) =
            let tsC = mapListC (fixTypeEqTypeC r) ts
                ts' = changedOr ts tsC
                c'  = case (c, ts') of
                        (CTypeclass ci, t1' : _)
                          | ci == idTypeEq, kind t1' == KNum ->
                              CTypeclass (setIdPosition (getPosition ci) idNumEq)
                        _ -> c
            in  if c' == c
                then case tsC of
                       Unchanged -> Unchanged
                       Changed _ -> Changed (CPred c ts')
                else Changed (CPred c' ts')
        psC   = mapListC fixCP ps
        bodyC = fixTypeEqTypeC r body
    in  changed2 (\ps' body' -> TForall vs (CQType ps' body'))
                 ps body psC bodyC
fixTypeEqTypeC _ _ = Unchanged

-----

addImpSyms :: ErrorHandle ->
              QInsts -> (SymTab, [EMsg]) -> CImportedSignature -> (SymTab, [EMsg])
addImpSyms errh insts (s, errs0) (CImpSign name qf (CSignature pkgName _ _ ds)) =
--        trace ("DEBUG: addImpSyms: " ++ name ++ "\n") $
        let mi = Nothing
            src_pkg = Just pkgName
            mkQuals name =
                -- if the package is imported qualified,
                -- only use the qualified name
                if qf
                then [name]
                else mkDefaultQuals name
            (s1, errs1) = mkTypeSyms errh mkQuals Nothing src_pkg M.empty ds insts s
            s2 = symAddFields mkQuals mi src_pkg s1 ds
            s3 = symAddVars mkQuals mi src_pkg s2 ds
        in  case (getTopVars s3 mi src_pkg ds) of
            Left msgs -> bsErrorUnsafe errh (errmsgs msgs)
            Right vs  ->
                (symAddCons mkQuals mi src_pkg (addVars mkQuals s3 vs) ds, errs0 ++ errs1)

-----

-- Get defined variables
getVD :: Id -> CDefn -> S.Set Id
getVD mi d = S.fromList (is ++ map (qualId mi) is)
  where is = getVDefIds d

-----

-- XXX could this be done by embedding the pragma in CValueSign,
-- XXX for instance, rather than by having to match a CPragma with
-- XXX its CValueSign?
makeDeprecatedLookup :: [CDefn] -> (Id -> Maybe String)
makeDeprecatedLookup ds i =
    let deps = [(i,s) | CPragma (Pproperties i props) <- ds,
                        PPdeprecate s <- props]
    in  lookup (unQualId i) deps

-----
