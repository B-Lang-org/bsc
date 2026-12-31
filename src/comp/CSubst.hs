module CSubst (
               CSEnv,
               CSubst(..),
               cSubst,
               cSubstN,
               cSubstQualsN,
               substDefaultTypes,
               substDefaultTypesAtUse,
               dtOrderedCQTIds
              ) where

import qualified Data.List as List
import CSyntax
import CType(mkTForall, freshForallSkolemsLike, allTyVarIds, replaceTyVarsCQ,
             getTyVarId, noTyVarNo)
import Subst(Types(..))
import Util(mapSnd)
import Id(Id, mkId, getIdBaseString, getIdPosition, setIdPosition)
import FStringCompat(mkFString)
import CFreeVars (getPV, getLDefs)
import qualified Data.Map as M
import qualified Data.Set as S


-- --------------------

-- (type ctor qualifier map, value ctor qualifier, variable map, tyvar map)
type CSEnv = (M.Map Id Id, M.Map Id Id, M.Map Id CExpr, M.Map TyVar Type)

-- Optional source type-binder scope for capture-avoiding default-clause
-- substitution: (inScopeIds, avoidIds, captureIds, scopeDepth, atUse).
-- atUse: the clauses are expanded where a default is used (see dtMarkUnbound).
data DTScope = DTScope !(S.Set Id) !(S.Set Id) !(S.Set Id) !Int !Bool

data CSEnvI =
    CSEnvI (M.Map Id Id) (M.Map Id Id) (M.Map Id CExpr) (M.Map TyVar Type) (Maybe DTScope)

toCSEnvI :: CSEnv -> CSEnvI
toCSEnvI (m1, m2, m3, m4) = CSEnvI m1 m2 m3 m4 Nothing

rmVarId :: CSEnvI -> Id -> CSEnvI
rmVarId (CSEnvI ctmap cmap vmap vtmap dt) i =
    CSEnvI ctmap cmap (M.delete i vmap) vtmap dt

rmVarIds :: CSEnvI -> [Id] -> CSEnvI
rmVarIds (CSEnvI ctmap cmap vmap vtmap dt) is =
    CSEnvI ctmap cmap (foldr M.delete vmap is) vtmap dt

rmTyVars :: CSEnvI -> [TyVar] -> CSEnvI
rmTyVars (CSEnvI ctmap cmap vmap vtmap dt) vs =
    CSEnvI ctmap cmap vmap (foldr M.delete vtmap vs) dt

-- --------------------

class CSubst a where
    cSubstI :: CSEnvI -> a -> a

cSubst :: (CSubst a) => CSEnv -> a -> a
cSubst env = cSubstI (toCSEnvI env)

cSubstN :: (CSubst a) => CSEnv -> a -> a
cSubstN r@(m1, m2, m3, m4) e =
    if M.null m1 && M.null m2 && M.null m3 && M.null m4
    then e
    else cSubstI (toCSEnvI r) e

instance (CSubst a) => CSubst [a] where
    cSubstI r xs = map (cSubstI r) xs

instance (CSubst a) => CSubst (Maybe a) where
    cSubstI _ Nothing = Nothing
    cSubstI r (Just x) = Just (cSubstI r x)

instance (CSubst a, CSubst b) => CSubst (a, b) where
    cSubstI r (x, y) = (cSubstI r x, cSubstI r y)

cSubstConId :: CSEnvI -> Id -> Id
cSubstConId (CSEnvI _ cmap _ _ _) i = M.findWithDefault i i cmap

cSubstMConId :: CSEnvI -> Maybe Id -> Maybe Id
cSubstMConId r (Just i) = Just (cSubstConId r i)
cSubstMConId _ Nothing  = Nothing

cSubstTConId :: CSEnvI -> Id -> Id
cSubstTConId (CSEnvI ctmap _ _ _ _) i = M.findWithDefault i i ctmap

cSubstMTConId :: CSEnvI -> Maybe Id -> Maybe Id
cSubstMTConId r (Just i) = Just (cSubstTConId r i)
cSubstMTConId _ Nothing  = Nothing

cSubstTyVar :: CSEnvI -> TyVar -> Type
cSubstTyVar (CSEnvI _ _ _ vtmap Nothing) v = M.findWithDefault (TVar v) v vtmap
cSubstTyVar (CSEnvI _ _ _ vtmap (Just _)) v@(TyVar u _ _) =
    case M.lookup v vtmap of
      Nothing -> TVar v
      Just (TVar (TyVar tid tnum tk)) ->
          TVar (TyVar (setIdPosition (getIdPosition u) tid) tnum tk)
      Just ty -> ty

freshDfltId :: S.Set Id -> Int -> Id -> Id
freshDfltId av depth orig = pick (0 :: Int)
  where
    pos  = getIdPosition orig
    base = getIdBaseString orig
    pick k =
        -- the written name first: a message can show this name
        let cand = mkId pos (mkFString (base ++ "#" ++ show depth ++ "_" ++ show k))
        in  if S.member cand av then pick (k + 1) else cand

dtBindLocalIds :: CSEnvI -> [Id] -> (CSEnvI, [Id])
dtBindLocalIds env@(CSEnvI _ _ _ _ Nothing) ids = (env, ids)
dtBindLocalIds (CSEnvI ctmap cmap vmap vtmap (Just (DTScope inSc0 av0 cap0 depth0 atUse))) rawIds =
    let step (inSc, av, cap, mp, revOut) u
          | S.member u inSc =
              (inSc, av, cap, mp, u : revOut)
          | S.member u cap =
              let freshId = freshDfltId av depth0 u
                  av' = S.insert freshId (S.insert u av)
                  mp' = M.insert (TyVar u noTyVarNo KStar) (cTVar freshId) mp
              in  -- foldl' evaluates the tuple only: evaluate what no later
                  -- step is sure to look at
                  av' `seq` mp' `seq`
                  ( S.insert u inSc
                  , av'
                  , S.insert freshId cap
                  , mp'
                  , freshId : revOut )
          | otherwise =
              let av' = S.insert u av
                  mp' = M.delete (TyVar u noTyVarNo KStar) mp
              in  av' `seq` mp' `seq`
                  ( S.insert u inSc
                  , av'
                  , cap
                  , mp'
                  , u : revOut )
        (inSc1, av1, cap1, vtmap1, revMapped) =
            List.foldl' step (inSc0, av0, cap0, vtmap, []) rawIds
    in  ( CSEnvI ctmap cmap vmap vtmap1 (Just (DTScope inSc1 av1 cap1 (depth0 + 1) atUse))
        , reverse revMapped )

-- A default clause is expanded where it is used, among the type variables
-- of that place.  A type variable in one of its type arguments that no
-- signature of the declaration binds must not find one of those, so it
-- becomes a type constructor of the same name, which names nothing; the
-- typechecker reports it as an unbound type variable (TCMisc.convTyAppArgs).
dtMarkUnbound :: CSEnvI -> CType -> CType
dtMarkUnbound (CSEnvI _ _ _ _ (Just (DTScope inSc _ _ _ True))) t0 = go S.empty t0
  where
    go bound t@(TVar (TyVar u _ _))
        | S.member u inSc || S.member u bound || getIdBaseString u == "_" = t
        | otherwise = TCon (TyCon u Nothing TIabstract)
    go bound (TAp f a) = TAp (go bound f) (go bound a)
    go bound (TForall vs (CQType ps b)) =
        let bound' = foldr (S.insert . getTyVarId) bound vs
        in  TForall vs (CQType [ CPred c (map (go bound') ts) | CPred c ts <- ps ]
                               (go bound' b))
    go _ t = t
dtMarkUnbound _ t = t

dtBindCQT :: CSEnvI -> CQType -> CSEnvI
dtBindCQT env@(CSEnvI _ _ _ _ Nothing) _ = env
dtBindCQT env cqt = fst (dtBindLocalIds env (dtOrderedCQTIds cqt))

cSubstDef :: CSEnvI -> CDef -> (CSEnvI, CDef)
cSubstDef r (CDefT i vs t cs) =
    let (r1, vsIds') = dtBindLocalIds r (map getTyVarId vs)
        vs' = zipWith (\(TyVar _ n k) nid -> TyVar nid n k) vs vsIds'
        r2  = dtBindCQT r1 t
        r3  = rmVarId r2 i
    in  (r2, CDefT i vs' (cSubstI r2 t) (cSubstI r3 cs))
cSubstDef r (CDef i t cs) =
    let r1 = dtBindCQT r t
        r2 = rmVarId r1 i
    in  (r1, CDef i (cSubstI r1 t) (cSubstI r2 cs))

instance CSubst CDefn where
    cSubstI r (CValueSign d) = CValueSign (cSubstI r d)
    cSubstI r (CValue i cs) =
        let r' = rmVarId r i
        in  CValue i (cSubstI r' cs)
    cSubstI _ d = d

instance CSubst CDef where
    cSubstI r d = snd (cSubstDef r d)

instance CSubst CClause where
    cSubstI r (CClause ps qs e) =
        let pvars = concatMap getPatVars ps
            r' = rmVarIds r pvars
            (r'', qs') = cSubstQuals r' qs
        in  CClause (cSubstI r ps) qs' (cSubstI r'' e)

instance CSubst CRule where
    cSubstI r (CRule rps mi qs e) =
        let (r', qs') = cSubstQuals r qs
        in  CRule rps (cSubstI r mi) qs' (cSubstI r' e)
    cSubstI r (CRuleNest rps mi qs rs) =
        let (r', qs') = cSubstQuals r qs
        in  CRuleNest rps (cSubstI r mi) qs' (cSubstI r' rs)

cSubstQualsN :: CSEnv -> [CQual] -> [CQual]
cSubstQualsN env@(m1, m2, m3, m4) qs =
    if M.null m1 && M.null m2 && M.null m3 && M.null m4
    then qs
    else snd $ cSubstQuals (toCSEnvI env) qs

cSubstQuals :: CSEnvI -> [CQual] -> (CSEnvI, [CQual])
cSubstQuals start_env old_qs =
    let cSubstQual (env, new_qs) (CQFilter e) =
            (env, CQFilter (cSubstI env e) : new_qs)
        cSubstQual (env, new_qs) (CQGen t p e) =
            let pvars = getPatVars p
                env' = rmVarIds env pvars
                new_q = CQGen (cSubstI env t) (cSubstI env p) (cSubstI env' e)
            in  (env', new_q : new_qs)
        (new_env, rev_new_qs) =
            foldl cSubstQual (start_env, []) old_qs
    in  (new_env, reverse rev_new_qs)

instance CSubst CExpr where
    cSubstI r (CLam ei@(Right i) e) =
        CLam ei (cSubstI (rmVarId r i) e)
    cSubstI r (CLam ei@(Left _) e) =
        CLam ei (cSubstI r e)
    cSubstI r (CLamT ei@(Right i) t e) =
        CLamT ei (cSubstI r t) (cSubstI (rmVarId r i) e)
    cSubstI r (CLamT ei@(Left _) t e) =
        CLamT ei (cSubstI r t) (cSubstI r e)
    cSubstI r (Cletseq ds e) =
        let (r', ds') = cSubstSeqDefls r ds
        in  Cletseq ds' (cSubstI r' e)
    cSubstI r (Cletrec ds e) =
        let vs = concatMap getDeflVars ds
            r' = rmVarIds r vs
        in  Cletrec (cSubstI r' ds) (cSubstI r' e)
    cSubstI r (CSelect e i) =
        CSelect (cSubstI r e) i
    cSubstI r (CCon i es) = CCon (cSubstConId r i) (cSubstI r es)
    cSubstI r (Ccase pos e arms) =
        let cSubstCaseArm (CCaseArm p qs armE) =
                let pvars = getPatVars p
                    r' = rmVarIds r pvars
                    (r'', qs') = cSubstQuals r' qs
                in  CCaseArm (cSubstI r p) qs' (cSubstI r'' armE)
        in  Ccase pos (cSubstI r e) (map cSubstCaseArm arms)
    cSubstI r (CStruct mb i ies) =
        CStruct mb (cSubstConId r i) (mapSnd (cSubstI r) ies)
    cSubstI r (CStructUpd e ies) =
        CStructUpd (cSubstI r e) (mapSnd (cSubstI r) ies)
    cSubstI r (Cwrite pos e1 e2) = Cwrite pos (cSubstI r e1) (cSubstI r e2)
    cSubstI _ e@(CAny {}) = e
    cSubstI (CSEnvI _ _ vmap _ _) (CVar i) =
        M.findWithDefault (CVar i) i vmap
    cSubstI r (CApply f es) = CApply (cSubstI r f) (cSubstI r es)
    cSubstI r (CTaskApply f es) = CTaskApply (cSubstI r f) (cSubstI r es)
    cSubstI r (CTaskApplyT f t es) =
        CTaskApplyT (cSubstI r f) (cSubstI r t) (cSubstI r es)
    cSubstI _ e@(CLit _) = e
    cSubstI r (CBinOp e1 i e2) =
        CBinOp (cSubstI r e1) i (cSubstI r e2)
    cSubstI r (CHasType e t) =
        let r' = dtBindCQT r t
        in  CHasType (cSubstI r' e) (cSubstI r' t)
    cSubstI r (CTyApp e ts) = CTyApp (cSubstI r e) (map (cSubstI r . dtMarkUnbound r) ts)
    cSubstI r (Cif pos e1 e2 e3) =
        Cif pos (cSubstI r e1) (cSubstI r e2) (cSubstI r e3)
    cSubstI r (CSub pos e1 e2) = CSub pos (cSubstI r e1) (cSubstI r e2)
    cSubstI r (CSub2 e1 e2 e3) = CSub2 (cSubstI r e1) (cSubstI r e2) (cSubstI r e3)
    cSubstI r (CSubUpdate pos e_vec (e_h, e_l) e_rhs) =
        CSubUpdate pos (cSubstI r e_vec) (cSubstI r e_h, cSubstI r e_l) (cSubstI r e_rhs)
    cSubstI r (Cmodule pos ss) = Cmodule pos (cSubstMStmts r ss)
    cSubstI r (Cinterface pos i ds) =
        Cinterface pos (cSubstMConId r i) (cSubstI r ds)
    cSubstI r (CmoduleVerilog m ui cs rs ses fs sch ps) =
        CmoduleVerilog (cSubstI r m) ui cs rs (mapSnd (cSubstI r) ses) fs sch ps
    cSubstI r (CForeignFuncC i t) = CForeignFuncC i (cSubstI r t)
    cSubstI r (Cdo b ss) = Cdo b (cSubstStmts r ss)
    cSubstI r (Caction pos ss) = Caction pos (cSubstStmts r ss)
    cSubstI r (Crules ps rs) = Crules ps (cSubstI r rs)
    cSubstI r (COper ops) = COper (cSubstI r ops)
    cSubstI r (CCon1 ti ci e) =
        CCon1 (cSubstTConId r ti) (cSubstConId r ci) (cSubstI r e)
    cSubstI r (CSelectTT ti e fi) =
        CSelectTT (cSubstTConId r ti) (cSubstI r e) fi
    cSubstI r (CCon0 mi ci) = CCon0 (cSubstMTConId r mi) (cSubstConId r ci)
    cSubstI r (CConT t i es) =
        CConT (cSubstTConId r t) (cSubstConId r i) (cSubstI r es)
    cSubstI r (CStructT t fs) =
        CStructT (cSubstI r t) (mapSnd (cSubstI r) fs)
    cSubstI r (CSelectT ti i) =
        CSelectT (cSubstTConId r ti) i
    cSubstI r (CConOutT ti ci) =
        CConOutT (cSubstTConId r ti) (cSubstConId r ci)
    cSubstI r (CLitT t l) = CLitT (cSubstI r t) l
    cSubstI r (CAnyT p uk t) = CAnyT p uk (cSubstI r t)
    cSubstI r (CmoduleVerilogT t m ui cs rs ses fs sch ps) =
        CmoduleVerilogT (cSubstI r t) (cSubstI r m) ui cs rs (mapSnd (cSubstI r) ses) fs sch ps
    cSubstI r (CForeignFuncCT i t) = CForeignFuncCT i (cSubstI r t)
    cSubstI r (CTApply e ts) = CTApply (cSubstI r e) (cSubstI r ts)
    cSubstI _ e@(Cattributes {}) = e


cSubstSeqDefls :: CSEnvI -> [CDefl] -> (CSEnvI, [CDefl])
cSubstSeqDefls r ds =
    let cSubstSeq (env, new_ds) d =
            let vs = getDeflVars d
                new_env = rmVarIds env vs
            in  (new_env, cSubstI env d : new_ds)
        (r', rev_ds') = foldl cSubstSeq (r, []) ds
    in  (r', reverse rev_ds')

instance CSubst CDefl where
    cSubstI r (CLValueSign d me) =
        let (rDef, d') = cSubstDef r d
        in  CLValueSign d' (snd (cSubstQuals rDef me))
    cSubstI r (CLValue i cs me) =
        let r' = rmVarId r i
        in  CLValue i (cSubstI r' cs) (snd (cSubstQuals r me))
    cSubstI r (CLMatch p e) =
        let pvars = getPatVars p
            r' = rmVarIds r pvars
        in  CLMatch (cSubstI r p) (cSubstI r' e)

instance CSubst CQType where
    cSubstI r (CQType preds t) = CQType (cSubstI r preds) (cSubstI r t)

instance CSubst CPred where
    cSubstI r (CPred (CTypeclass cls) ts) =
        CPred (CTypeclass (cSubstTConId r cls)) (map (cSubstI r) ts)

instance CSubst Type where
    cSubstI r (TVar v) = cSubstTyVar r v
    cSubstI r (TCon (TyCon i k s)) = TCon (TyCon (cSubstTConId r i) k s)
    cSubstI _ t@(TCon (TyNum {})) = t
    cSubstI _ t@(TCon (TyStr {})) = t
    cSubstI r (TAp t1 t2) = TAp (cSubstI r t1) (cSubstI r t2)
    cSubstI _ t@(TGen {}) = t
    cSubstI r@(CSEnvI _ _ _ vtmap _) tf@(TForall vs cqt)
        | M.null vtmap = TForall vs (cSubstI r cqt)
        | otherwise =
            -- only a free variable of the quantified type can be replaced
            let activePairs = [ (v, ty) | v <- tv tf, Just ty <- [M.lookup v vtmap] ]
            in  if null activePairs
                then TForall vs (cSubstI (rmTyVars r vs) cqt)
                else
                  let avoidIds = S.unions (allTyVarIds tf
                                           : S.fromList (map (getTyVarId . fst) activePairs)
                                           : map (allTyVarIds . snd) activePairs)
                      tmpVs = freshForallSkolemsLike avoidIds vs
                      opened = replaceTyVarsCQ (zip vs (map TVar tmpVs)) cqt
                  in  mkTForall tmpVs (cSubstI (rmTyVars (rmTyVars r vs) tmpVs) opened)
    cSubstI _ t@(TDefMonad {}) = t

instance CSubst CPat where
    cSubstI r (CPCon i ps) = CPCon (cSubstConId r i) (map (cSubstI r) ps)
    cSubstI r (CPstruct mb i ips) =
        CPstruct mb (cSubstConId r i) (mapSnd (cSubstI r) ips)
    cSubstI _ p@(CPVar {}) = p
    cSubstI r (CPAs i p) = CPAs i (cSubstI r p)
    cSubstI _ p@(CPAny {}) = p
    cSubstI _ p@(CPLit {}) = p
    cSubstI _ p@(CPMixedLit {}) = p
    cSubstI r (CPOper ops) =
        let cSubstOp (CPRand p) = CPRand (cSubstI r p)
            cSubstOp (CPRator n i) = CPRator n i
        in  CPOper (map cSubstOp ops)
    cSubstI r (CPCon1 ti ci p) =
        CPCon1 (cSubstTConId r ti) (cSubstConId r ci) (cSubstI r p)
    cSubstI r (CPConTs ti ci ts ps) =
        CPConTs (cSubstTConId r ti) (cSubstConId r ci)
            (cSubstI r ts) (cSubstI r ps)

cSubstStmts :: CSEnvI -> [CStmt] -> [CStmt]
cSubstStmts start_env old_ss =
    let fn (env, new_ss) old_s =
            let (env', new_s) = cSubstStmt env old_s
            in  (env', new_s : new_ss)
        rev_new_ss = snd $ foldl fn (start_env, []) old_ss
    in  reverse rev_new_ss

cSubstStmt :: CSEnvI -> CStmt -> (CSEnvI, CStmt)
cSubstStmt env (CSBindT p me pps t e) =
    let pvars = getPatVars p
        env' = rmVarIds env pvars
        new_s = CSBindT (cSubstI env p) (cSubstI env me) pps (cSubstI env t) (cSubstI env e)
    in  (env', new_s)
cSubstStmt env (CSBind p me pps e) =
    let pvars = getPatVars p
        env' = rmVarIds env pvars
        new_s = CSBind (cSubstI env p) (cSubstI env me) pps (cSubstI env e)
    in  (env', new_s)
cSubstStmt env (CSletseq ds) =
    let (env', ds') = cSubstSeqDefls env ds
        new_s = CSletseq ds'
    in  (env', new_s)
cSubstStmt env (CSletrec ds) =
    let vs = concatMap getDeflVars ds
        env' = rmVarIds env vs
        new_s = CSletrec (map (cSubstI env) ds)
    in  (env', new_s)
cSubstStmt env (CSExpr me e) =
    let new_s = CSExpr me (cSubstI env e)
    in  (env, new_s)

cSubstMStmts :: CSEnvI -> [CMStmt] -> [CMStmt]
cSubstMStmts start_env old_ss =
    let cSubstMStmt (env, new_ss) (CMStmt s) =
            let (env', new_s) = cSubstStmt env s
            in  (env', CMStmt new_s : new_ss)
        cSubstMStmt (env, new_ss) (CMrules e) =
            let new_s = CMrules (cSubstI env e)
            in  (env, new_s : new_ss)
        cSubstMStmt (env, new_ss) (CMinterface e) =
            let new_s = CMinterface (cSubstI env e)
            in  (env, new_s : new_ss)
        cSubstMStmt (env, new_ss) (CMTupleInterface pos es) =
            let new_s = CMTupleInterface pos (map (cSubstI env) es)
            in  (env, new_s : new_ss)
        rev_new_ss = snd $ foldl cSubstMStmt (start_env, []) old_ss
    in  reverse rev_new_ss

instance CSubst COp where
    cSubstI r (CRand e) = CRand (cSubstI r e)
    cSubstI _ (CRator n i) = CRator n i

-- -----

getDeflVars :: CDefl -> [Id]
getDeflVars = getLDefs

getPatVars :: CPat -> [Id]
getPatVars = S.toList . getPV

-- --------------------

-- Simultaneous capture-avoiding substitution of source type-variable Ids in
-- default method/field and definition clauses via CSubst.  Nested local
-- CDef/CDefT/CHasType declarations quantify any type variables in their CQType
-- not already in scope; if such a local binder collides with free type
-- variables of targetTys or use-site bound variables (extraAvoidIds), it is
-- alpha-renamed to a fresh non-synthetic Id.
substDefaultTypes :: [Id] -> [Id] -> [Type] -> [CClause] -> [CClause]
substDefaultTypes = substDefaultTypes' False

-- The same for the clauses of a default where it is used: varIds are all
-- the type variables that the declaration binds for the clauses.
substDefaultTypesAtUse :: [Id] -> [Id] -> [Type] -> [CClause] -> [CClause]
substDefaultTypesAtUse = substDefaultTypes' True

substDefaultTypes' :: Bool -> [Id] -> [Id] -> [Type] -> [CClause] -> [CClause]
substDefaultTypes' atUse extraAvoidIds varIds targetTys clauses
  | null clauses = clauses
  | not atUse && null varIds && null extraAvoidIds = clauses
  | otherwise = map (cSubstI env0) clauses
  where
    initMap = M.fromList [ (TyVar vId noTyVarNo KStar, ty)
                         | (vId, ty) <- zip varIds targetTys ]
    inScope0 = S.fromList varIds
    capture0 = S.fromList (extraAvoidIds ++ [ getTyVarId v | ty <- targetTys, v <- tv ty ])
    avoid0   = S.union inScope0 capture0
    env0     = CSEnvI M.empty M.empty M.empty initMap (Just (DTScope inScope0 avoid0 capture0 0 atUse))

dtOrderedCQTIds :: CQType -> [Id]
dtOrderedCQTIds (CQType ps t) =
    reverse (snd (List.foldl' (goType S.empty) (List.foldl' (goPred S.empty) (S.empty, []) ps) [t]))
  where
    goPred masked st (CPred _ ts) = List.foldl' (goType masked) st ts
    goType masked st@(seen, acc) (TVar (TyVar u _ _))
      | S.member u masked || S.member u seen = st
      | otherwise = (S.insert u seen, u : acc)
    goType masked st (TAp l r) = goType masked (goType masked st l) r
    goType masked st (TForall bvs (CQType fps fb)) =
        let masked' = List.foldl' (\m bv -> S.insert (getTyVarId bv) m) masked bvs
        in  goType masked' (List.foldl' (goPred masked') st fps) fb
    goType _ st _ = st
