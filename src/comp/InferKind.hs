{-# LANGUAGE PatternGuards #-}
module InferKind(inferKinds) where
import Data.List((\\))
import qualified Data.Set as S
import qualified Data.Map as M
import Util(map_insertMany)
import Error(internalError, EMsg, ErrMsg(..))
import Id
import PreIds(idTypeEq, isTypeEqDictId)
import CSyntax
import CType(mkKFun)
import CFreeVars(getFQTyVars, getCPTyVars)
import SymTab
import KIMisc
import PFPrint

--import Debug.Trace


inferKinds :: Id -> SymTab -> [CDefn] -> Either EMsg (M.Map Id Kind)
inferKinds mi s ds = run $ do
    let get (Ctype ik _ _) = getIK ik
        get (Cdata { cd_name = name }) = getIK name
        get (Cstruct _ _ ik _ _ _) = getIK ik
        get (Cclass _ _ ik _ _ ats _) = do
            ik_entry <- getIK ik
            atf_entries <- mapM getATFIK ats
            return (ik_entry ++ concat atf_entries)
        get (CItype ik _ _) = getIK ik
        get (CIclass _ _ ik _ _ _ _) = getIK ik
        get (CprimType ik) = getIK ik
        get _ = return []
        getIK (IdK i) = do v <- newKVar (Just i); return [(i, v)]
        getIK (IdKind i k) = return [(i, k)]
        getIK (IdPKind i pk) = do k <- convertPKindToKind pk; return [(i, k)]
        getATFIK (CAssocDepFun ca_name _ _) = do
            v <- newKVar (Just ca_name); return [(ca_name, v)]
    ass <- mapM get ds
    -- assumptions about the types defined in this package
    let as = concat ass
    -- a list of the assumps from this package, those assumps qualified,
    -- and the assumps about types from imported packages (the symtab)
    -- XXX this relies on the order of M.fromList, to bias earlier pairs
    let as' = -- place these first, so that they are shadowed by
              -- any assumps of the same name in "as"
              [(i, k) | (i, TypeInfo _ k _ _ _) <- getAllTypes s ] ++
              as ++
              map (\ (n,v) -> (qualId mi n, v)) as
    let localDefs = S.fromList (map fst as ++ map (qualId mi . fst) as)
        isPrelTypeEq i =
            isTypeEqDictId i ||
            (not (S.member i localDefs) &&
             case findType s i of
               Just (TypeInfo (Just qi) _ _ _ _) -> qi == idTypeEq
               _ -> False)
    let as_map = M.fromList as'
    mapM_ (inferKDefn isPrelTypeEq as_map) ds
    s <- getKSubst
    --trace(ppReadable as') $ return ()
    return (fmap (groundK . apKSu s) as_map)

convertPKindToKind :: PartialKind -> KI Kind
convertPKindToKind (PKNoInfo) = do v <- newKVar Nothing; return v
convertPKindToKind (PKStar) = return KStar
convertPKindToKind (PKNum) = return KNum
convertPKindToKind (PKStr) = return KStr
convertPKindToKind (PKfun l r) = do l' <- convertPKindToKind l
                                    r' <- convertPKindToKind r
                                    return (Kfun l' r')

type Assumps = M.Map Id Kind

makeAssump :: Id -> KI (Id, Kind)
makeAssump i = do v <- newKVar (Just i); return (i, v)

inferKDefn :: (Id -> Bool) -> Assumps -> CDefn -> KI ()
inferKDefn isPrelTE as (Ctype ik vs ct) = do
    let i = iKName ik
        con_k = mustFindK i as
    (as', mk) <- unifyDefArgs i con_k vs
    ctk <- kcCType isPrelTE (map_insertMany as' as) ct
    unifyDefAlias i con_k as' mk ct ctk
inferKDefn isPrelTE as (Cdata { cd_name = ik,
                                cd_type_vars = vs,
                                cd_original_summands = ocs,
                                cd_internal_summands = cs }) = do
    let i = iKName ik
        con_k = mustFindK i as
        isWhereData = any (\cos -> case cos_con_type cos of Just _ -> True; Nothing -> False) ocs
        hdrSet = S.fromList vs
    (as', mk) <- unifyDefArgs i con_k vs
    let as'' = map_insertMany as' as
        doSummand summand
          | isWhereData = do
              let ex_vs = [ v
                          | v <- S.toList (getFQTyVars (CQType [] (cis_arg_type summand)))
                          , not (S.member v hdrSet) ]
              ex_as <- mapM makeAssump ex_vs
              kcCTypeStar isPrelTE (map_insertMany ex_as as'') (cis_arg_type summand)
          | otherwise =
              kcCTypeStar isPrelTE as'' (cis_arg_type summand)
    mapM_ doSummand cs
    unifyDefStar i con_k as' mk
inferKDefn isPrelTE as (Cstruct _ _ ik vs fs _) = do
    let i = iKName ik
        con_k = mustFindK i as
    (as', mk) <- unifyDefArgs i con_k vs
    let as'' = map_insertMany as' as
        doField field = do
                let vs' = getFQTyVarsL (cf_type field) \\ vs
                as''' <- mapM makeAssump vs'
                kcCQTypeStar isPrelTE (map_insertMany as''' as'') (cf_type field)
    mapM_ doField fs
    unifyDefStar i con_k as' mk
inferKDefn isPrelTE as (Cclass _ ps ik vs _ ats fs) = do
    let i = iKName ik
        con_k = mustFindK i as
    (v_as, mk) <- unifyDefArgs i con_k vs
    -- there may be additional variables in the superclass
    -- XXX we should confirm that they are dependent utimately on "vs"
    let pvs = concatMap (S.toList . getCPTyVars) ps \\ vs
    pv_as <- mapM makeAssump pvs
    let as' = map_insertMany (v_as ++ pv_as) as
        doField field = do
                let fvs = getFQTyVarsL (cf_type field) \\ (vs ++ pvs)
                fv_as <- mapM makeAssump fvs
                kcCQTypeStar isPrelTE (map_insertMany fv_as as') (cf_type field)
    mapM_ doField fs
    mapM_ (inferCPred isPrelTE as') ps
    -- Constrain the kind of each associated type function constructor
    let v_ks = map snd v_as
    mapM_ (inferKATF as vs v_ks) ats
    unifyDefStar i con_k v_as mk
inferKDefn isPrelTE as (Cinstance qt@(CQType ps t) _) = do
    as' <- mapM makeAssump (getFQTyVarsL qt)
    let as'' = map_insertMany as' as
    mapM_ (inferCPred isPrelTE as'') ps
    kcCTypeStar isPrelTE as'' t
inferKDefn _ _ _ = return ()

-- Infer the kind of an associated type function from its parameters.
-- The ATF params must be class type variables, so their kinds come from
-- the class param kinds.  The result kind is the kind of the RHS variable.
inferKATF :: Assumps -> [Id] -> [Kind] -> CAssocDepFun -> KI ()
inferKATF as class_vs v_ks (CAssocDepFun ca_name ca_params ca_rhs) = do
    let atf_k    = mustFindK ca_name as
        vs_kind_map = M.fromList (zip class_vs v_ks)
        param_ks = [ M.findWithDefault KStar p vs_kind_map | p <- ca_params ]
        result_k = M.findWithDefault KStar ca_rhs vs_kind_map
        expected_k = mkKFun param_ks result_k
    unifyDef ca_name atf_k expected_k

inferCPred :: (Id -> Bool) -> Assumps -> CPred -> KI ()
inferCPred isPrelTE as (CPred (CTypeclass i) ts) =
    kcCTypeStar isPrelTE as (cTApplys (cTCon i) ts)


kcCType :: (Id -> Bool) -> Assumps -> CType -> KI Kind
kcCType _ as (TVar (TyVar i _ _)) =
    case M.lookup i as of
    Just k -> return k
    Nothing -> err (getPosition i, EUnboundTyVar (pfpString i))
kcCType _ _ (TCon (TyNum _ _)) = return KNum
kcCType _ _ (TCon (TyStr _ _)) = return KStr
kcCType isPrelTE as (TCon (TyCon i _ _))
    | isPrelTE i = do
        kv <- newKVar Nothing
        return (Kfun kv (Kfun kv KStar))
    | otherwise =
        case M.lookup i as of
          Just k -> return k
          Nothing -> err (getPosition i, EUnboundTyCon (pfpString i))
kcCType isPrelTE as (TAp f a) = do
    fk <- kcCType isPrelTE as f
    ak <- kcCType isPrelTE as a
    v <- unifyFunc f fk a ak
    return v
kcCType isPrelTE as (TForall vs cqt) = do
    let as' = foldr (\(TyVar i _ k) m -> M.insert i k m) as vs
    kcCQTypeStar isPrelTE as' cqt
    return KStar
kcCType _ _ (TGen _ _) = internalError ("kcCType: TGen")
kcCType _ _ (TDefMonad _) = internalError ("kcCType: TDefMonad")

kcCTypeStar :: (Id -> Bool) -> Assumps -> CType -> KI ()
kcCTypeStar isPrelTE as t = do
    k <- kcCType isPrelTE as t
    unifyType t k KStar

kcCQTypeStar :: (Id -> Bool) -> Assumps -> CQType -> KI ()
kcCQTypeStar isPrelTE as (CQType ps t) = do
    mapM_ (inferCPred isPrelTE as) ps
    kcCTypeStar isPrelTE as t


getFQTyVarsL :: CQType -> [Id]
getFQTyVarsL qt = S.toList (getFQTyVars qt)

mustFindK :: Id -> M.Map Id Kind -> Kind
mustFindK i m | (Just k) <- M.lookup i m = k
mustFindK i m = internalError ("InferKind.mustFindK" ++ show i)
