{-# LANGUAGE PatternGuards #-}
module ISyntaxCheck(iGetKind,
                    tCheckIPackage,
                    tCheckIModule) where

import Data.List (mapAccumL)
import qualified Data.Map as M
import qualified Data.Set as S
import qualified EquivalenceClass as EC

import ErrorUtil(internalError)
import Flags(Flags)
import PPrint hiding(empty)
import Position
import Id
import PreIds
import ISyntax
import IType(iTypeAtfFree, iTypeGroundKind, sameITypeNode)
import ISyntaxSubst(tSubst, tSubstBatch)
import ATFRules(ATFRules, buildATFRules)
import ISyntaxUtil
import Changed(changedOrId)
import IExpandUtils
import SymTab(SymTab, mustFindClass, findSClass, getAllTypes, TypeInfo(..))

import Pred
import CType
import TCMisc
import TIMonad

import IOUtil(progArgs)
import Util(tracep, fromJustOrErr)

doTraceICheck :: Bool
doTraceICheck = "-trace-icheck" `elem` progArgs

trace_icheck :: String -> a -> a
trace_icheck = tracep doTraceICheck

-----

eqType :: Flags -> SymTab -> Env -> IType -> IType -> Bool
-- The same interned node.  Not `t == t'`: equality on IType skips the
-- kinds of ITForAll binders, which the next clause compares.
eqType _ _ _ t t' | sameITypeNode t t' =
    trace_icheck ("eqType: same node: " ++ ppReadable t) True
eqType flags symt r (ITForAll i k t) (ITForAll i' k' t') =
    k == k' &&
    eqType flags symt (addK i k r) t (tSubst i' (ITVar i) t')
eqType flags symt r t t' = eqType0 flags symt r t t'

eqType0 :: Flags -> SymTab -> Env -> IType -> IType -> Bool
eqType0 flags symt r@(E _ _ eqs _ _) t t' =
    let r_direct = t == t'
        r_ec = EC.isEqual eqs t t'
        r_eq1 = eqType1 flags symt r t t'
        result = r_direct || r_ec || r_eq1 ||
                 eqTypeNum flags symt r t t'
    in trace_icheck ("eqType0: " ++ ppReadable t ++ " =?= " ++ ppReadable t'
                     ++ " direct=" ++ show r_direct
                     ++ " ec=" ++ show r_ec
                     ++ " eq1=" ++ show r_eq1
                     ++ " result=" ++ show result) $
       result

-- The commutative numeric type constructors, identified by name: Ids
-- embedded in ITypes are normalized on entry to the intern layer and
-- carry no props, so this must not be an IdProp test.
commutativeTCons :: [Id]
commutativeTCons = [idAdd, idMax, idMin, idMul, idNumEq]

eqType1 :: Flags -> SymTab -> Env -> IType -> IType -> Bool

-- hack to make commutative type constructors work
eqType1 flags symt r (ITAp (ITAp (ITAp (ITCon i _ _) t1) t2) t3)
                     (ITAp (ITAp (ITAp (ITCon i' _ _) t1') t2') t3')
    | (i == i') && (i `elem` commutativeTCons) =
    eqType0 flags symt r t3 t3' &&
    (((eqType0 flags symt r t1 t1') && (eqType0 flags symt r t2 t2')) ||
     ((eqType0 flags symt r t1 t2') && (eqType0 flags symt r t2 t1')))

-- look for arrows and add any dictionaries
eqType1 flags symt r (ITAp (ITAp (ITCon tc _ _) tA) tB)
                     (ITAp (ITAp (ITCon tc' _ _) tA') tB')
    | (tc == idArrow noPosition) && (tc' == idArrow noPosition) =
    trace_icheck ("eqType1 arrow: adding dict from " ++ ppReadable tA) $
    let r2 = addDict symt tA r
    in  eqType0 flags symt r tA tA' && eqType0 flags symt r2 tB tB'

eqType1 flags symt r (ITAp f a) (ITAp f' a') =
    eqType0 flags symt r f f' && eqType0 flags symt r a a'
eqType1 _ _ _ (ITVar i) (ITVar i') = i == i'
eqType1 _ _ _ (ITCon i _ _) (ITCon i' _ _) = i == i'
eqType1 _ _ _ (ITNum n) (ITNum n') = n == n'
eqType1 _ _ _ _ _ = False

-- Decide if two (numeric) types are equal by creating a NumEq proviso
-- in CSyntax and applying "satisfy".  In addition to the explicit
-- preds from the env's PredEnv, we inject the env's numeric-kind EC
-- equivalences as NumEq preds.  Without that, predicates implied by
-- the env --- e.g. `Bits (a, b) sab <= (Bits a sa, Bits b sb, Add sa
-- sb sab)` decomposes the parent's `SizeOf (a, b) ≡ sab` link into
-- only the three sub-preds; fundep-derived sub-goals like `NumEq sa
-- sa'` (when the env has two `Bits a _` dicts with different result
-- vars) cannot be discharged even though the EC records `sa ≡ sa'`.
eqTypeNum :: Flags -> SymTab -> Env -> IType -> IType -> Bool
eqTypeNum flags symt r@(E _ _ ecRaw _ _) t1 t2
    -- Attempt to save time by weeding out cases without TAdd, SizeOf, etc
    -- (since there's no use trying to equate "n" and "m", for instance)
    -- XXX can we also weed out when the kind is not numeric?
    | isITAp t1 || isITAp t2 =
    let numEqCls = mustFindClass symt (CTypeclass idNumEq)
        (r', t1') = convType r t1
        (rWithT2@(E _ _ _ (PredEnv _ m s) _), t2') = convType r' t2
        boundTVs = M.elems m
        -- For each numeric-kind EC class, emit a spanning tree of
        -- equalities (n-1 pairs, not all n*(n-1)/2) --- satisfy chases
        -- transitively via unification, so this is enough.
        ecNumEqITypes =
            [ (x, y)
            | cls@(x:rest) <- EC.classes ecRaw
            , kCheck r x == Just IKNum
            , y <- rest
            ]
        (_, ecNumEqTypes) =
            mapAccumL (\env (a, b) -> let (env1, ta) = convType env a
                                          (env2, tb) = convType env1 b
                                      in  (env2, (ta, tb)))
                      rWithT2 ecNumEqITypes
        satisfyEq = do
          eqs <- mapM mkEPred (S.toList s)
          ecEqs <- mapM (\(a, b) -> mkEPred (IsIn numEqCls [a, b]))
                        ecNumEqTypes
          addBoundTVs boundTVs
          addExplPreds (eqs ++ ecEqs)
          vp <- mkVPredFromPred [] (IsIn numEqCls [t1', t2'])
          satisfyFV boundTVs (eqs ++ ecEqs) [vp]
        ti_result = tiResult (runTI flags False symt satisfyEq)
        result = case ti_result of
                   Right ([],_) -> True
                   _ -> False
    in  trace_icheck ("eqTypeNum: " ++ ppReadable t1 ++ " =?= " ++ ppReadable t2
                      ++ " preds=" ++ ppReadable (S.toList s)
                      ++ " result=" ++ show result
                      ++ (case ti_result of
                            Left msgs -> " err=" ++ show msgs
                            Right (vps, _) -> " remaining=" ++ ppReadable vps)) $
        result
 where isITAp (ITAp _ _) = True
       isITAp _          = False
eqTypeNum _ _ _ _ _ = False

-------

-- Inlined, so that a caller builds the payload (e, t) only on the
-- failure path; assertFailed holds the message code once.
{-# INLINE assert #-}
assert :: (PPrint e, Show t) => Bool -> String -> e -> t -> a -> a
assert ok s e t x = if ok then x else assertFailed s e t

{-# NOINLINE assertFailed #-}
assertFailed :: (PPrint e, Show t) => String -> e -> t -> a
assertFailed s e t = internalError ("assert failed: " ++ s ++ "\n" ++ ppReadable e ++ "\n" ++ (show t))

type EqTy = Env -> IType -> IType -> Bool

tCheck :: Flags -> SymTab -> ATFRules -> Env -> EqTy -> IExpr a -> IType
tCheck flags symt rules r eqTy ec@(ILam i t e) =
    -- assert (kCheckErr r t == IKStar) "ILam" (ec, kCheckErr r t) $
        trace_icheck ("tCheck ILam: " ++ ppReadable i ++ " :: " ++ ppReadable t) $
        itFun t (tCheck flags symt rules (addT symt i t r) eqTy e)
tCheck flags symt rules r eqTy ec@(IAps f0 ts [a]) =
        let f = iAps f0 ts []
            -- fullTypeNormalizer rewrites applications of associated type
            -- functions only: without one, the type is already normal
            norm t | iTypeAtfFree t = t
                   | otherwise = changedOrId (fullTypeNormalizer rules) t
            at = norm $ tCheck flags symt rules r eqTy a
            (rt, at') =
                case norm $ tCheck flags symt rules r eqTy f of
                    ITAp (ITAp arr at') rt | arr == itArrow -> (rt, at')
                    tt -> internalError ("tCheck IAp: " ++ ppReadable(ec, f, tt))
            eq_result = eqTy r at at'
        in  trace_icheck ("tCheck IAps: at=" ++ ppReadable at
                          ++ " at'=" ++ ppReadable at'
                          ++ " eq=" ++ show eq_result) $
            assert eq_result "IAp"
               (r, ec, a, (at, at') {-, (f,ft),(a,at)-}) (at, at') rt
tCheck flags symt rules r eqTy (IAps f ts (e:es)) =
    tCheck flags symt rules r eqTy (IAps (IAps f ts [e]) [] es)
tCheck _ _ _ r _ (IVar i) = findT i r
tCheck flags symt rules r eqTy (ILAM i k e) =
    ITForAll i k (tCheck flags symt rules (addK i k r) eqTy e)
tCheck flags symt rules r eqTy ec@(IAps e [t] []) =
        case tCheck flags symt rules r eqTy e of
        ITForAll i k rt ->
            let kt = kCheckErr r t
                rt'= tSubst i t rt
            in  trace_icheck ("tCheck IAP: t=" ++ ppReadable t
                              ++ " k=" ++ ppReadable k ++ " kt=" ++ ppReadable kt) $
                assert (k == kt) "IAP" (ec, (i,k,rt), kt) (k, kt) rt'
        tt -> internalError ("tCheck IAP: " ++ ppReadable (ec, tt))
-- Several type arguments: instantiate all binders with one substitution, or
-- one at a time when a binder repeats or could capture an argument's free
-- variable.
tCheck flags symt rules r eqTy ec@(IAps f ts@(_:_:_) []) =
    instTypes r ec (tCheck flags symt rules r eqTy f) ts
tCheck _ _ _ _ _ (ICon c ic) = iConType ic
tCheck flags symt rules r eqTy (IAps f [] []) =
    trace_icheck ("tCheck IAps []: " ++ show f) $
    tCheck flags symt rules r eqTy f
tCheck _ _ _ _ _ (IRefT t _ _ _) = t
--tCheck _ _ _ _ e = internalError ("no match in tCheck: " ++ ppReadable e)

-- Instantiate a polymorphic type with type arguments, checking kinds in order.
instTypes :: Env -> IExpr a -> IType -> [IType] -> IType
instTypes r ec ft ts
    | Just (bks, body) <- peelForAlls (length ts) ft
    , let is = map fst bks
          argVs = S.unions (map fTVars ts)
    , S.size (S.fromList is) == length is
    -- argVs is only computed if the search meets a binder
    , not (any (bindsAny argVs) (body : ts)) =
        foldr checkKind (tSubstBatch (M.fromList (zip is ts)) body)
              (zip ts bks)
    | otherwise = foldl instOne ft ts
  where checkKind (t, (i, k)) x =
            let kt = kCheckErr r t
            in  assert (k == kt) "IAP" (ec, (i, k), kt) (k, kt) x
        instOne rt t =
            case rt of
              ITForAll i k rt' -> checkKind (t, (i, k)) (tSubst i t rt')
              tt -> internalError ("tCheck IAP: " ++ ppReadable (ec, tt))

peelForAlls :: Int -> IType -> Maybe ([(Id, IKind)], IType)
peelForAlls 0 t = Just ([], t)
peelForAlls n (ITForAll i k t) = do (bks, body) <- peelForAlls (n - 1) t
                                    return ((i, k) : bks, body)
peelForAlls _ _ = Nothing

-- whether the type binds any of the given variables
bindsAny :: S.Set Id -> IType -> Bool
bindsAny vs (ITForAll i _ t) = i `S.member` vs || bindsAny vs t
bindsAny vs (ITAp f a) = bindsAny vs f || bindsAny vs a
bindsAny _ _ = False

kCheck :: Env -> IType -> Maybe IKind
kCheck r (ITForAll i k t) = do
  kr <- kCheck (addK i k r) t
  return (IKFun k kr)
kCheck r tc@(ITAp f a) = do
  kf <- kCheck r f
  case kf of
    IKFun ka kr ->
        do ka' <- kCheck r a
           assert (ka' == ka) "ITAp" (tc, (f, kf), (ka', ka)) (ka', ka) $ return kr
    k -> internalError ("kCheck " ++ ppReadable (tc, k))
kCheck r (ITVar i) = findK i r
kCheck r (ITCon _ k _) = return k
kCheck r (ITNum _) = return IKNum
kCheck r (ITStr _) = return IKStr

iGetKind :: IType -> Maybe IKind
iGetKind = kCheck emptyEnv

-- a kind error is an internal error
kCheckErr :: Env -> IType -> IKind
kCheckErr r t =
    -- A closed type has one kind in every environment, and its node keeps
    -- that kind.  Nothing: an open type, an ill-kinded one, or the
    -- free-variable cache is off; the walk finds the kind or the error.
    case iTypeGroundKind t of
      Just k  -> k
      Nothing -> kCheckErrNode r t

kCheckErrNode :: Env -> IType -> IKind
kCheckErrNode r (ITForAll i k t) = let kr = kCheckErr (addK i k r) t
                                   in  kr `seq` IKFun k kr
kCheckErrNode r tc@(ITAp f a) =
  case kCheckErr r f of
    kf@(IKFun ka kr) ->
        let ka' = kCheckErr r a
        in  assert (ka' == ka) "ITAp" (tc, (f, kf), (ka', ka)) (ka', ka) kr
    k -> internalError ("kCheck " ++ ppReadable (tc, k))
kCheckErrNode r t@(ITVar i) =
    case findK i r of
      Just k -> k
      Nothing -> internalError ("findK: " ++ ppReadable (r, t))
kCheckErrNode _ (ITCon _ k _) = k
kCheckErrNode _ (ITNum _) = IKNum
kCheckErrNode _ (ITStr _) = IKStr

tCheckIPackage :: Flags -> SymTab -> IPackage a -> Bool
tCheckIPackage flags symt (IPackage pi _ _ ds) =
    let r  = envWithATFIndex symt
        rules = buildATFRules flags symt
        defOK (IDef i t e _) =
            trace_icheck ("=== tCheckIPackage defOK: " ++ ppReadable i ++ " :: " ++ ppReadable t) $
            let t' = tCheck flags symt rules r (eqType flags symt) e
            in  assert (eqType flags symt r t' t) "defOK1"
                    (i,e,(t,t')) (t, t') True
    in  all defOK ds

tCheckIModule :: Flags -> SymTab -> IModule a -> Bool
tCheckIModule flags symt (IModule { imod_type_args  = iks,
                                    imod_local_defs = ds,
                                    imod_rules      = rs,
                                    imod_interface  = ifc }) =
        let eqTy _ = (==) -- Just direct equality, no other manipulations.
            rules = buildATFRules flags symt
            r = foldr (\ (i, k) r -> addK i k r) (envWithATFIndex symt) iks
            defOK (IDef i t e _) =
                let t' = tCheck flags symt rules r eqTy e
                in  assert (t == t') "defOK2"
                        (i,e,(t,t')) (t, t') True
            ifcOK (IEFace i _ maybe_e maybe_r _ _) =
                       (case maybe_e of
                          Just (e,t) -> defOK (IDef i t e [])
                          _ -> True)
                       &&
                       (case maybe_r of
                          Just rs -> rulesOK rs
                          _ -> True)

            rulesOK (IRules sps rs) = all ruleOK rs
            ruleOK (IRule { irule_pred = p , irule_body = a }) =
                let tp = tCheck flags symt rules r eqTy p
                    ta = tCheck flags symt rules r eqTy a
                in
                    assert (tp == itBit1) "ruleOK p"
                        (p, tp) (p, tp) True &&
                    assert (ta == itAction) "ruleOK a"
                        (a, ta) (p, tp) True
        in  all defOK ds && rulesOK rs && all ifcOK ifc

-------

data Env = E (M.Map Id IType) (M.Map Id IKind) (EC.EquivClasses IType) PredEnv ATFIndex

-- For kind checks only (iGetKind): they add no dictionary, and there is
-- no symbol table here to list the ATFs from.  Reading the list is an
-- internal error, not a silent "no ATFs".
emptyEnv :: Env
emptyEnv = E M.empty M.empty EC.empty emptyPredEnv
             (internalError "ISyntaxCheck.emptyEnv: no ATF index")

envWithATFIndex :: SymTab -> Env
envWithATFIndex symt = E M.empty M.empty EC.empty emptyPredEnv (mkATFIndex symt)

-- One entry per associated type function (ATF) in scope:
-- (class id, qualified ATF id, kind, TIatf sort).
type ATFIndex = [(Id, Id, Kind, TISort)]

-- The symtab type map contains one entry per visible alias (qualified
-- and unqualified) of each type, all sharing one TypeInfo.  Keep a
-- single entry per ATF by matching only the canonical alias.
-- Out of line: inlined, the trace call makes envWithATFIndex too large
-- to inline, and tCheckIPackage then loses the specialization of
-- eqType for its starting environment (more allocation per definition).
{-# NOINLINE mkATFIndex #-}
mkATFIndex :: SymTab -> ATFIndex
mkATFIndex symt =
    trace_icheck "mkATFIndex: listing the ATFs in scope" $
    [ (acId, qatfId, atfK, ti)
    | (atfId, TypeInfo (Just qatfId) atfK _ ti@(TIatf { atf_class_id = acId }) _)
          <- getAllTypes symt
    , atfId == qatfId
    ]

addDict :: SymTab -> IType -> Env -> Env
addDict symt t e@(E tm km eqs ps ai) =
    trace_icheck ("addDict: " ++ ppReadable t ++ " -> eqs: " ++ ppReadable new_eqs) $
    E tm km eqs' ps' ai
  where new_eqs = case t of
                    (ITAp (ITAp (ITCon i _ _) t1) t2)
                         | i == idLog   -> [(ITAp iTLog t1, t2)]
                         | i == idNumEq -> [(t1, t2)]
                    (ITAp (ITAp (ITAp (ITCon i _ _) t1) t2) t3)
                         -- XXX should we also equate T#(t2,t1)
                         | i == idAdd -> [(ITAp (ITAp iTAdd t1) t2, t3)]
                         | i == idMax -> [(ITAp (ITAp iTMax t1) t2, t3)]
                         | i == idMin -> [(ITAp (ITAp iTMin t1) t2, t3)]
                         | i == idMul -> [(ITAp (ITAp iTMul t1) t2, t3)]
                         | i == idDiv -> [(ITAp (ITAp iTDiv t1) t2, t3)]
                    -- For classes with type functions: add ATF equivalences.
                    -- E.g., for Container f e with "type Elem f = e":
                    -- dict type "Container a Maybe" adds (Elem a, Maybe)
                    otherwise -> atfEqsFromDict ai t
        eqs' = let eqFn (x,y) ec = EC.equate x y ec
               in  foldr eqFn eqs new_eqs
        ps' = addPred symt e t

-- Generate type function equivalences from a class dictionary type.
-- For a class with "type Elem f = e", when dict type "Container a Maybe"
-- is added, produce the equivalence (Elem a, Maybe).
atfEqsFromDict :: ATFIndex -> IType -> [(IType, IType)]
atfEqsFromDict ai dictType =
    let (hd, classArgs) = splitITAp dictType
        -- Convert Kind to IKind
        kToIK KStar = IKStar
        kToIK KNum  = IKNum
        kToIK KStr  = IKStr
        kToIK (Kfun a b) = IKFun (kToIK a) (kToIK b)
        kToIK (KVar _) = IKStar
    in case hd of
         ITCon cid _ _ ->
           [ (atfApp, targetArg)
           -- Build the ATF tycon from the canonical qualified id
           -- (ti_qual_id): ITCon Ids must be qualified (enforced by
           -- IType.mkITCon).
           | (acId, qatfId, atfK, ti@(TIatf { atf_param_idxs = pIdxs
                                            , atf_target_idx = tIdx }))
               <- ai
           , acId == cid
           , tIdx < length classArgs
           , all (\idx -> idx >= 0 && idx < length classArgs) pIdxs
           , let paramArgs = [ classArgs !! idx | idx <- pIdxs ]
                 targetArg = classArgs !! tIdx
                 atfTyCon = ITCon qatfId (kToIK atfK) ti
                 atfApp = foldl ITAp atfTyCon paramArgs
           ]
         _ -> []

addT :: SymTab -> Id -> IType -> Env -> Env
addT symt i t (E tm km eqs ps ai) =
    trace_icheck ("addT: " ++ ppReadable i ++ " :: " ++ ppReadable t) $
    addDict symt t $ E (M.insert i t tm) km eqs ps ai

addK :: Id -> IKind -> Env -> Env
addK i k (E tm km eqs ps ai) = E tm (M.insert i k km) eqs ps ai

findT :: Id -> Env -> IType
findT i (E tm _ _ _ _) =
    case M.lookup i tm of
        Just t -> t
        Nothing -> internalError ("ISyntaxCheck.findT " ++ ppString i ++ "\n" ++ ppReadable (M.toList tm))

findK :: Id -> Env -> Maybe IKind
findK i (E _ km _ _ _) = M.lookup i km

instance PPrint Env where
    pPrint d _ (E tm km eqs ps _) =
        text "Env" <+>
        (pPrint d 0 (M.toList tm) $$
         pPrint d 0 (M.toList km) $$
         pPrint d 0 (EC.classes eqs) $$
         text "PredEnv")

------

data PredEnv = PredEnv Int (M.Map Id TyVar) (S.Set Pred.Pred)

emptyPredEnv :: PredEnv
emptyPredEnv = PredEnv 0 M.empty S.empty

convType :: Env -> IType -> (Env, Type)
convType _ (ITForAll i k t) = internalError ("convType: ITForAll " ++ ppReadable (i, k, t))
convType r (ITAp t1 t2) =
    let (r', t1') = convType r t1
        (r'', t2') = convType r' t2
    in  (r'', TAp t1' t2')
convType r@(E tm km eqs (PredEnv n m s) ai) (ITVar i) =
    case (M.lookup i m) of
      Just tyvar -> (r, TVar tyvar)
      Nothing ->
          let k = fromJustOrErr ("findK: " ++ ppReadable (r, i)) $ findK i r
              tyvar = TyVar i n (iToCK k)
              r' = E tm km eqs (PredEnv (n+1) (M.insert i tyvar m) s) ai
          in  (r', TVar tyvar)
convType r (ITCon i k s) = (r, TCon (TyCon i (Just (iToCK k)) s))
convType r (ITNum n) = (r, TCon (TyNum n noPosition))
convType r (ITStr s) = (r, TCon (TyStr s noPosition))

convTypes :: Env -> [IType] -> (Env, [Type])
convTypes r [] = (r, [])
convTypes r (t:ts) = let (r', t') = convType r t
                         (r'', ts') = convTypes r' ts
                     in  (r'', t':ts')

addPred :: SymTab -> Env -> IType -> PredEnv
addPred symt r@(E _ _ _ ps _) t =
    let
        res =
            case (splitITAp t) of
              (ITCon i _ _, as) | (Just cls) <- findSClass symt (CTypeclass i)
                -> let (r', as') = convTypes r as
                   in  Just (r', IsIn cls as')
              _ -> Nothing
    in
        case res of
          Just (E _ _ _ (PredEnv n m s) _, new_pred) ->
              PredEnv n m (S.insert new_pred s)
          Nothing -> ps

------
