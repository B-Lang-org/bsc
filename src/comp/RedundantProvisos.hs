-- Warn (with -warn-redundant-provisos) about the provisos of a top-level
-- definition that survive context reduction, and so become dictionary
-- parameters, but that the typechecked body never uses.  Provisos that
-- context reduction removes cost nothing and are not reported.
--
-- The check has two steps.  It first proposes written provisos, from the
-- signature provisos that context reduction kept (with their ancestry back
-- to the written provisos) and from the typechecked package.  It then
-- reduces and typechecks the definition again without the proposed
-- provisos, and reports them only if the definition keeps its type and
-- still typechecks.  A reported proviso can therefore be deleted, and the
-- provisos reported for one definition can be deleted together.
--
-- The second step sees the definition and not its callers, so the first
-- step leaves out what only a caller would notice.  A proviso whose own
-- class passes no dictionary (a numeric class, or a class with no methods
-- or superclasses) is never proposed: such a proviso asserts sizes or
-- serves typing, and an unused dictionary under it comes from a type
-- function in its arguments.  Nor is one whose fundep determines a type
-- variable that the type or a proviso that stays also names, or that
-- another proposed proviso also determines, as the size in
-- (Bits t n, Add n _pad (SizeOf r)) or (Bits a n, Bits b n): it relates
-- that variable to the rest of the signature.  A proviso that is there only
-- to restrict callers cannot be told from a leftover, and is reported.
--
-- What is proposed depends on what the body needs, not on which dictionary
-- the typechecker took it from.  A superclass selected from one dictionary
-- parameter counts as a use of the parameter for that superclass (in either
-- argument order, for a commutative class), when the definition has one,
-- and otherwise of every parameter that has it as a superclass.  A proviso
-- is then proposed when its dictionary is unused, or when another proviso
-- that stays has it as a superclass: with (Arith a, Literal a), a body that
-- uses only a literal makes Arith a redundant, and one that also adds makes
-- Literal a redundant, whichever dictionary the literal was taken from.
module RedundantProvisos(
        checkRedundantProvisos
    ) where

import Control.Monad(when)
import Data.Array((!), accumArray, listArray)
import Data.List(find, isInfixOf)
import qualified Data.Map as M
import qualified Data.Set as S

import Assump(Assump(..))
import CFreeVars(getFVE, fvSetToFreeVars, getFTCC)
import CSyntax
import CType(allTyCons, isGeneratedTVar)
import CtxRed(SignProvisos(..))
import Error(EMsg, ErrMsg(..), ErrorHandle, bsWarning)
import Flags(Flags)
import GenWrapUtils(genSuffix)
import Id
import PFPrint
import Pragma(Pragma(..), PProp(..))
import Pred
import Scheme(Scheme(..))
import StdPrel(isPreClass)
import Subst(Types(..), mkSubst)
import SymTab(SymTab, findType, findField, findCon, findVar, findSClass,
              TypeInfo(..), FieldInfo(..), ConInfo(..), VarInfo(..))
import Type(HasKind(..))
import TypeCheck(cCtxReduceDef, typeChecksAlone)
import Util(stableOrdNub)

-- The packages are as written (before context reduction) and as
-- typechecked; context reduction of the former gave the signature provisos.
-- The symbol tables are the one that context reduction used and the one
-- that typechecking used.
checkRedundantProvisos :: ErrorHandle -> Flags -> SymTab -> SymTab -> CPackage ->
                          [SignProvisos] -> CPackage -> IO ()
checkRedundantProvisos errh flags symt symt_tc user_pkg sps tc_pkg = do
    let CPackage _ _ _ _ _ uds _ = user_pkg
        CPackage _ _ _ _ _ tds _ = tc_pkg
        names = S.fromList [ getIdBaseString i | Right i <- map getName uds ]
        pragma_ids = S.fromList (concat [ pragmaIds p | CPragma p <- uds ])
        -- Exclusion: synthesize and noinline boundaries and foreign function
        -- imports fix their own types (GenWrap and GenFuncWrap add a
        -- companion with a suffixed name).
        boundary i = i `S.member` pragma_ids ||
                     genSuffix `isInfixOf` getIdBaseString i ||
                     (getIdBaseString i ++ genSuffix) `S.member` names
        user_defs = M.fromList [ (i, d) | CValueSign d@(CDef i _ _) <- uds ]
        tc_defs = M.fromList [ (i, d) | d@(CValueSign (CDefT i _ _ _)) <- tds ]
        msgs = concat [ checkDef flags symt symt_tc d sp tc
                      | sp <- sps, not (null (sp_reduced sp)),
                        let i = sp_id sp, not (boundary i),
                        Just d <- [M.lookup i user_defs],
                        Just tc <- [M.lookup i tc_defs] ]
    when (not (null msgs)) $ bsWarning errh msgs
  where
    -- other properties (doc, deprecate, port names) make no boundary
    pragmaIds (Pproperties i pps) = [ i | any isBoundary pps ]
    pragmaIds (Pnoinline is) = is
    isBoundary PPverilog = True
    isBoundary (PPforeignImport _) = True
    isBoundary _ = False

-- the given type constructors and those their synonyms expand to
closeSyns :: SymTab -> S.Set Id -> [Id] -> S.Set Id
closeSyns _ seen [] = seen
closeSyns symt seen (c:cs)
    | c `S.member` seen = closeSyns symt seen cs
    | otherwise =
        let more = case findType symt c of
                     Just ti | TItype _ t <- ti_sort ti ->
                         [ i | TyCon i _ _ <- allTyCons t ]
                     _ -> []
        in  closeSyns symt (S.insert c seen) (more ++ cs)

checkDef :: Flags -> SymTab -> SymTab -> CDef -> SignProvisos -> CDefn -> [EMsg]
checkDef flags symt symt_tc (CDef i (CQType cps ut) cs)
         (SignProvisos _ written reduced rt) tc
    | Just used <- usedDicts fresh preds tc = analyse used
  where
    n_red = length reduced
    ks = [0 .. n_red - 1]
    preds = map removePredPositions reduced
    preds_arr = listArray (0, n_red - 1) preds
    rpred k = preds_arr ! k
    clauses = case tc of
                CValueSign (CDefT _ _ _ cs) -> cs
                _ -> []
    -- type variables the typechecked body mentions (an improvement the
    -- body relied on shows up here even without a dictionary)
    body_tvs = case clauses of
                 [CClause _ [] e] -> tv e
                 _ -> []
    visible = S.fromList (tv ut ++ tv rt ++ body_tvs)
    -- type constructors the type and the body mention, through synonyms,
    -- including those in the declared types of the variables, methods,
    -- fields and constructors the body uses (typing a use can need the
    -- associated types its declared type names)
    tycons = closeSyns symt S.empty
               ([ c | TyCon c _ _ <- concatMap allTyCons
                                       (ut : rt : concatMap (refTypes symt) refs) ] ++
                S.toList (S.unions (map getFTCC clauses)))
    refs = refsAll refsC clauses []

    -- Exclusion: numeric classes and classes with no methods or
    -- superclasses have no dictionary to pass, so they are not reported on
    -- their own.
    memberless (IsIn c _) = memberlessClass c
    emptyDict (IsIn c _) = noDictClass c
    -- Exclusion: a proviso that typing may need although its dictionary is
    -- unused.  A memberless class with a fundep or an associated type exists
    -- only for typing; if typing resolves any associated type (SizeOf
    -- included), the instance that resolves it may need such a proviso
    -- without a trace in the typechecked body, so it stays unless another
    -- supplies it.  Otherwise, a class whose associated type the type, the
    -- body or a field the body uses names, or a fundep that determines a
    -- type variable seen elsewhere (the type, the body, or a proviso that
    -- stays).
    typingOnly p@(IsIn c _) =
        not (isPreClass c) && memberless p &&
        (any or (funDeps c) || not (null (assocTypes c))) && resolvesAssoc
    resolvesAssoc = any isAssoc (S.toList tycons)
    isAssoc c = case findType symt c of
                  Just ti | TIatf {} <- ti_sort ti -> True
                  _ -> False
    namesAssoc (IsIn c _) =
        or [ a `S.member` tycons | (TyCon a _ _, _, _) <- assocTypes c ]
    determined (IsIn c ts) =
        [ v | row <- funDeps c, (True, t) <- zip row ts, v <- tv t ]

    -- the written provisos each reduced proviso comes from: itself, or the
    -- roots of its reduction ancestry (several, if reduction joined them)
    direct_roots = [ [ w | (w, (_, wps)) <- zip [0 :: Int ..] written,
                           or [ samePred q wp
                              | q <- p : [ q' | PredAncestor q' _ <- anc ],
                                wp <- wps ] ]
                   | PredWithPositions p _ anc <- reduced ]
    -- Expanding a type function or an associated type during reduction
    -- records no ancestry, but the provisos it makes share fresh type
    -- variables (ones the signature does not name) with those they came
    -- with; such a proviso takes the roots of the attributed ones that share
    -- a fresh variable with it, directly or through other such provisos.
    sig_tvs = S.fromList (tv ut ++ concat [ tv ts | (CPred _ ts, _) <- written ])
    fresh v = not (v `S.member` sig_tvs)
    pred_tvs_arr = listArray (0, n_red - 1) (map tv preds)
    fresh_list = [ S.fromList (filter fresh (tv p)) | p <- preds ]
    direct_roots_arr = listArray (0, n_red - 1) direct_roots
    fresh_arr = listArray (0, n_red - 1) fresh_list
    unattributed_ks = [ k | k <- ks, null (direct_roots_arr ! k) ]
    connected vs j = not (S.null (S.intersection vs (fresh_arr ! j)))
    inherited k = grow (S.singleton k) (fresh_arr ! k)
      where grow g vs =
              let g' = S.union g (S.fromList [ j | j <- unattributed_ks,
                                                   connected vs j ])
                  vs' = S.unions (map (fresh_arr !) (S.toList g'))
              in  if S.size g' == S.size g
                  then stableOrdNub (concat [ r | (j, r) <- zip ks direct_roots,
                                                  not (null r), connected vs j ])
                  else grow g' vs'
    roots_list = [ if null r then inherited k else r
                 | (k, r) <- zip ks direct_roots ]
    roots_arr = listArray (0, n_red - 1) roots_list
    roots k = roots_arr ! k
    supers_list = map superClosure preds
    supers_arr = listArray (0, n_red - 1) supers_list
    n_wr = length written
    wis = [0 .. n_wr - 1]
    written_arr = listArray (0, n_wr - 1) written
    -- the reduced provisos that come from each written one, in order
    from_w_arr = accumArray (flip (:)) [] (0, n_wr - 1)
                   [ (w, k) | k <- reverse ks, w <- roots k ]
    from_w w = from_w_arr ! w

    def_str = pfpString (unQualId i)
    wcpred w = fst (written_arr ! w)
    -- the written provisos whose own class passes a dictionary
    dictW w = maybe False (not . noDictClass)
                    (findSClass symt (cpred_tc (wcpred w)))
    -- the type variables of a written proviso, and those its fundeps
    -- determine
    varsW_arr = listArray (0, n_wr - 1) [ tv ts | (CPred _ ts, _) <- written ]
    detW_arr = listArray (0, n_wr - 1)
                 [ case findSClass symt c of
                     Just cl -> [ v | row <- funDeps cl, (True, t) <- zip row ts,
                                      v <- tv t ]
                     Nothing -> []
                 | (CPred c ts, _) <- written ]
    varsW w = varsW_arr ! w
    detW w = detW_arr ! w
    -- Exclusion: a written proviso whose fundep determines a type variable
    -- (a size, for Bits) that the type or a written proviso that stays also
    -- names, or that another one deleted with it also determines.  It
    -- relates the variable to the rest of the signature: deleting it would
    -- leave the variable ambiguous (T0079) or drop the relation.  The test
    -- is for a proviso in "dels"; the written provisos that name each type
    -- variable are counted once for the set (one in "dels" names only what
    -- it determines).
    type_tvs = S.fromList (tv ut)
    linkedIn dels = \ w -> any shared (detW w)
      where shared v = v `S.member` type_tvs ||
                       M.findWithDefault (0 :: Int) v counts > 1
            counts = M.fromListWith (+)
                       [ (v, 1) | w' <- wis, v <- S.toList (names w') ]
            names w' = S.fromList (if w' `S.member` dels then detW w' else varsW w')

    -- The rules of this pass only propose; a trial decides.  Whether the
    -- definition, without the written provisos in "dels", still reduces to
    -- the same type (a deleted proviso must not take a type improvement or
    -- the kind of a type variable with it) and still typechecks.
    deletable dels =
        case cCtxReduceDef flags symt (CValueSign (CDef i (CQType kept ut) cs)) of
          Right d@(CValueSign (CDef _ (CQType _ rt') _)) ->
              sameSigType rt rt' && typeChecksAlone flags symt_tc d
          _ -> False
      where kept = [ cp | (w, cp) <- zip [0 :: Int ..] cps,
                          not (w `S.member` dels) ]

    -- Only written provisos that can go whole are reported: one that
    -- reduces to something typing needs, or a reduced proviso traced to no
    -- written one, would have to be rewritten, not deleted.
    analyse used = map msg dels_final
      where
        used_arr = listArray (0, n_red - 1) used
        unused k = not (used_arr ! k)
        -- another proviso that the body uses has it as a superclass
        impliedByUsed k =
            or [ sameUpToFundeps fresh (rpred k) q
               | j <- ks, j /= k, used_arr ! j, q <- drop 1 (supers_arr ! j) ]
        reportable k = (unused k || impliedByUsed k) && not (emptyDict (rpred k))
        -- whether a reduced proviso that goes can go on its own (unused and
        -- not needed for typing), or because one in "staying" supplies it
        -- (itself or as a superclass); "seen" has the type variables that
        -- the type, the body and the provisos in "staying" name
        canDropAlone seen k =
            unused k && not (typingOnly p) && not (namesAssoc p) &&
            not (any (`S.member` seen) (determined p))
          where p = rpred k
        canGo staying seen k =
            canDropAlone seen k ||
            or [ sameUpToFundeps fresh (rpred k) q
               | j <- S.toList staying, q <- supers_arr ! j ]
        seenWith staying =
            visible `S.union`
            S.fromList (concatMap (pred_tvs_arr !) (S.toList staying))
        -- the reduced provisos that stay when the written ones in "dels"
        -- are deleted (those whose source is unknown stay)
        stayingFor dels =
            S.fromList [ k | k <- ks, null (roots k) ||
                                      any (not . (`S.member` dels)) (roots k) ]
        -- Propose as redundant the written provisos that can be deleted
        -- together: every reduced proviso that goes with them can go.  Start
        -- from those that supply a reported one, and give up the last that
        -- fails until the rest hold.
        pruneDels dels =
            let dset = S.fromList dels
                staying = stayingFor dset
                seen = seenWith staying
                linked = linkedIn dset
                fails w = linked w ||
                          not (all (canGo staying seen)
                                   [ k | k <- from_w w,
                                         not (k `S.member` staying) ])
            in  case find fails (reverse dels) of
                  Nothing -> dels
                  Just w -> pruneDels (filter (/= w) dels)
        cands = [ w | w <- wis, dictW w, any reportable (from_w w) ]
        proposed = pruneDels cands
        -- Report what a trial confirms: the proposed provisos together or,
        -- failing that, the ones that trials confirm when those that do not
        -- go together are halved.  Each trial also deletes what is confirmed
        -- so far, so what is reported has been tried as one set; it need not
        -- be the largest set that could go.
        dels_set = confirm S.empty proposed
        dels_final = S.toAscList dels_set
        confirm acc [] = acc
        confirm acc ws
            | deletable acc' = acc'
            | [_] <- ws = acc
            | otherwise = let (l, r) = splitAt (length ws `div` 2) ws
                          in  confirm (confirm acc l) r
          where acc' = foldr S.insert acc ws
        staying_final = stayingFor dels_set
        seen_final = seenWith staying_final
        -- The provisos that stay and supply the needed reduced provisos that
        -- go with w: the first written one that supplies them all, else the
        -- first for each (a reduced proviso stands in where no written
        -- source is known).
        suppliers w =
            let goes = [ k | k <- from_w w, not (k `S.member` staying_final),
                             not (canDropAlone seen_final k) ]
                supsOf k = [ j | j <- S.toList staying_final,
                                 any (sameUpToFundeps fresh (rpred k))
                                     (supers_arr ! j) ]
                writtenOf k = S.fromList [ w' | j <- supsOf k, w' <- roots j,
                                                not (w' `S.member` dels_set) ]
                common = case map writtenOf goes of
                           [] -> S.empty
                           (s:ss) -> foldr S.intersection s ss
                picks = [ (k, S.lookupMin (writtenOf k)) | k <- goes ]
                named = S.toList (S.fromList [ w' | (_, Just w') <- picks ])
                unnamed = stableOrdNub [ pfpString (rpred j)
                                       | (k, Nothing) <- picks,
                                         j <- take 1 (supsOf k) ]
            in  case S.lookupMin common of
                  Just w' -> [pfpString (wcpred w')]
                  Nothing -> map (pfpString . wcpred) named ++ unnamed
        msg w = (getPosition (wcpred w),
                 WRedundantProviso def_str (pfpString (wcpred w)) (suppliers w))
checkDef _ _ _ _ _ _ = []

-- A class that passes no dictionary: a numeric class, or one with no
-- methods or superclasses
noDictClass :: Class -> Bool
noDictClass c = isPreClass c || memberlessClass c

memberlessClass :: Class -> Bool
memberlessClass c =
    null (super c) && case tyConOf c of
                        TyCon _ _ (TIstruct SClass ms) -> null ms
                        _ -> False

-- Predicate equality that identifies a generated type variable by its
-- number, without comparing its name.
samePred :: Pred -> Pred -> Bool
samePred (IsIn c ts) (IsIn c' ts') =
    name c == name c' && length ts == length ts' && and (zipWith sameType ts ts')

-- As samePred, but an argument that a functional dependency determines
-- from the others may differ when, in the first predicate, it is a type
-- variable that the signature does not name: the dependency forces the two
-- equal, and nothing that the user wrote refers to the first.
sameUpToFundeps :: (TyVar -> Bool) -> Pred -> Pred -> Bool
sameUpToFundeps fresh (IsIn c ts) (IsIn c' ts') =
    name c == name c' && length ts == length ts' &&
    or [ and [ sameType t t' || (det && freshVar t)
             | (det, t, t') <- zip3 row ts ts' ]
       | row <- funDeps c ]
  where freshVar (TVar v) = fresh v
        freshVar _ = False

sameType :: Type -> Type -> Bool
sameType (TVar v) (TVar v')
    | isGeneratedTVar v || isGeneratedTVar v' = tv_num v == tv_num v'
    | otherwise = v == v'
sameType (TAp l r) (TAp l' r') = sameType l l' && sameType r r'
sameType (TCon tc) (TCon tc') = tc == tc'
sameType (TGen _ g) (TGen _ g') = g == g'
sameType _ _ = False

-- Whether two reduced types of a signature are the same, the kinds of
-- their type variables included (type equality does not compare kinds).
sameSigType :: Type -> Type -> Bool
sameSigType t t' = sameType t t' && map kind (tv t) == map kind (tv t')

-- A predicate and all its superclasses, each once, with the other argument
-- order of a commutative class (TCMisc.bySuperE adds the same).
superClosure :: Pred -> [Pred]
superClosure p0 = go S.empty [p0]
  where
    go _ [] = []
    go seen (p@(IsIn c ts) : ps)
        | p `S.member` seen = go seen ps
        | otherwise = p : go (S.insert p seen) (commuted p ++ supers ++ ps)
      where s = mkSubst (zip (csig c) ts)
            supers = map (apSub s . snd) (super c)

-- the other argument order of a predicate of a commutative class (Add, Mul)
commuted :: Pred -> [Pred]
commuted (IsIn c (t1:t2:ts)) | isComm c = [IsIn c (t2:t1:ts)]
commuted _ = []

-- Whether the typechecked definition uses each of its dictionary
-- parameters (one per context-reduced proviso, in order).  Passing the
-- dictionary on counts as a use.  A superclass selected from a dictionary
-- counts as a use of the parameter for that superclass, if there is one,
-- and otherwise of every parameter that has it as a superclass, so the
-- answer does not depend on which dictionary the typechecker selected it
-- from (TCMisc.bySuperE).  A selection bound to a variable that nothing
-- uses is not a use.  A parameter that occurs in the body only where the
-- walk below does not look is counted as used.
usedDicts :: (TyVar -> Bool) -> [Pred] -> CDefn -> Maybe [Bool]
usedDicts fresh preds (CValueSign (CDefT _ _ _ [CClause ps [] body]))
    | length ps == length preds, Just ds <- mapM pvar ps =
        let fvs = S.fromList (fvSetToFreeVars (getFVE body))
            refs = refsE body []
            idx = M.fromList (zip ds [0 :: Int ..])
            selected = [ (mv, d, path) | RSuper mv d path <- refs ]
            -- a selection from a variable that is not a parameter uses it
            direct = S.fromList ([ v | RVar v <- refs ] ++
                                 [ d | (_, d, _) <- selected, M.notMember d idx ])
            live (Just v) = v `S.member` direct
            live Nothing = True
            inSuper = S.fromList [ d | (_, d, _) <- selected ]
            superUses = S.fromList
                          [ k | (mv, d, path) <- selected, live mv,
                                Just j <- [M.lookup d idx], k <- superUsers j path ]
            usedK k d = (d `S.member` fvs &&
                         (d `S.member` direct || not (d `S.member` inSuper))) ||
                        k `S.member` superUses
        in  Just (zipWith usedK [0 ..] ds)
  where pvar (CPVar d) = Just d
        pvar _ = Nothing
        preds_arr = listArray (0, length preds - 1) preds
        ips = zip [0 :: Int ..] preds
        superUsers j path =
            case foldl selectSuper (Just (preds_arr ! j)) path of
              Nothing -> [j]
              Just p ->
                case [ k | (k, q) <- ips, any (sameEither q) (p : commuted p) ] of
                  [] -> [ k | (k, q) <- ips,
                              any (sameEither p) (drop 1 (superClosure q)) ]
                  ks -> ks
        sameEither p q = sameUpToFundeps fresh p q || sameUpToFundeps fresh q p
usedDicts _ _ _ = Nothing

-- The superclass with the given name of a predicate's class
selectSuper :: Maybe Pred -> (Id, Id) -> Maybe Pred
selectSuper mp (_, s) = do
    IsIn c ts <- mp
    let sub = mkSubst (zip (csig c) ts)
    case [ apSub sub sp | (CTypeclass i, sp) <- super c, i == s ] of
      (sp:_) -> Just sp
      [] -> Nothing

-- A variable and the superclasses selected from it in turn (class and
-- superclass ids), as the typechecker writes the selection
superSelection :: CExpr -> Maybe (Id, [(Id, Id)])
superSelection e0 = fmap (\ (d, rev) -> (d, reverse rev)) (go e0)
  where
    go (CVar d) = Just (d, [])
    go (CApply (CTApply (CSelectT c s) _) [e]) = do
        (d, rev) <- go e
        return (d, (c, s) : rev)
    go _ = Nothing

-- A variable, a field (of the given type, if known) or a constructor that
-- the body uses, selects, constructs, updates or matches, or a superclass
-- selected from a variable (bound to a variable by a let, if it is).
data Ref = RVar Id | RField (Maybe Id) Id | RCon Id
         | RSuper (Maybe Id) Id [(Id, Id)]

-- the declared types of a variable, field or constructor
refTypes :: SymTab -> Ref -> [Type]
refTypes symt (RVar v) =
    case findVar symt v of
      Just vi | (_ :>: Forall _ (qs :=> t)) <- vi_assump vi ->
          t : concat [ ts | IsIn _ ts <- map removePredPositions qs ]
      _ -> []
refTypes _ (RSuper _ _ _) = []
refTypes symt (RField mti f) =
    let fis = maybe [] id (findField symt f)
        fis' = [ fi | Just ti <- [mti], fi <- fis, fi_id fi == ti ]
    in  concat [ schemeType (fi_assump fi) : maybe [] (: []) (fi_orig_type fi)
               | fi <- if null fis' then fis else fis' ]
refTypes symt (RCon c) =
    [ schemeType (ci_assump ci) | ci <- maybe [] id (findCon symt c) ]

schemeType :: Assump -> Type
schemeType (_ :>: Forall _ (_ :=> t)) = t

-- The refs functions add to the front of the list they are given.  Appending
-- the lists of the subterms instead would copy the list of a left operand
-- once for each level of a left-nested expression.
refsAll :: (a -> [Ref] -> [Ref]) -> [a] -> [Ref] -> [Ref]
refsAll f xs k = foldr f k xs

refsC :: CClause -> [Ref] -> [Ref]
refsC (CClause ps qs e) = refsAll refsP ps . refsAll refsQ qs . refsE e

refsE :: CExpr -> [Ref] -> [Ref]
refsE expr | Just (d, path@(_:_)) <- superSelection expr = refsSuper Nothing d path
refsE expr =
  case expr of
    CVar v -> (RVar v :)
    CLam _ e -> refsE e
    CLamT _ _ e -> refsE e
    Cletseq ds e -> refsAll refsDl ds . refsE e
    Cletrec ds e -> refsAll refsDl ds . refsE e
    CSelect e f -> (RField Nothing f :) . refsE e
    CCon c es -> (RCon c :) . refsAll refsE es
    Ccase _ e as -> refsE e . refsAll refsArm as
    CStruct _ ti fs -> refsFields (Just ti) fs . refsAll (refsE . snd) fs
    CStructUpd e fs -> refsFields Nothing fs . refsAll refsE (e : map snd fs)
    Cwrite _ l r -> refsE l . refsE r
    CApply f es -> refsAll refsE (f:es)
    CTaskApply f es -> refsAll refsE (f:es)
    CTaskApplyT f _ es -> refsAll refsE (f:es)
    CBinOp l o r -> (RVar o :) . refsE l . refsE r
    CHasType e _ -> refsE e
    Cif _ c t e -> refsAll refsE [c, t, e]
    CSub _ v i -> refsE v . refsE i
    CSub2 v h l -> refsAll refsE [v, h, l]
    CSubUpdate _ v (h, l) r -> refsAll refsE [v, h, l, r]
    Cmodule _ ss -> refsAll refsMS ss
    Cinterface _ mi ds -> refsAll (\ d -> (RField mi (getLName d) :))
                                  (filter isNamed ds) .
                          refsAll refsDl ds
    CmoduleVerilog e _ _ _ ses _ _ _ -> refsAll refsE (e : map snd ses)
    CmoduleVerilogT _ e _ _ _ ses _ _ _ -> refsAll refsE (e : map snd ses)
    Cdo _ ss -> refsAll refsS ss
    Caction _ ss -> refsAll refsS ss
    Crules _ rs -> refsAll refsR rs
    COper os -> refsAll refsE [ e | CRand e <- os ]
    CCon1 _ c e -> (RCon c :) . refsE e
    CSelectTT ti e f -> (RField (Just ti) f :) . refsE e
    CCon0 _ c -> (RCon c :)
    CConT _ c es -> (RCon c :) . refsAll refsE es
    CStructT t fs -> refsFields (leftCon t) fs . refsAll (refsE . snd) fs
    CSelectT ti f -> (RField (Just ti) f :)
    CTApply e _ -> refsE e
    CAny _ _ -> id
    CLit _ -> id
    CForeignFuncC _ _ -> id
    CLitT _ _ -> id
    CAnyT _ _ _ -> id
    CForeignFuncCT _ _ -> id
    Cattributes _ -> id
  where isNamed (CLMatch _ _) = False
        isNamed _ = True
        refsArm (CCaseArm p qs c) = refsP p . refsAll refsQ qs . refsE c

-- the fields that a struct expression or pattern names
refsFields :: Maybe Id -> [(Id, a)] -> [Ref] -> [Ref]
refsFields mti = refsAll (\ (f, _) -> (RField mti f :))

refsP :: CPat -> [Ref] -> [Ref]
refsP pat =
  case pat of
    CPCon c ps -> (RCon c :) . refsAll refsP ps
    CPstruct _ ti fs -> refsFields (Just ti) fs . refsAll (refsP . snd) fs
    CPAs _ p -> refsP p
    CPOper os -> refsAll refsP [ p | CPRand p <- os ]
    CPCon1 _ c p -> (RCon c :) . refsP p
    CPConTs _ c _ ps -> (RCon c :) . refsAll refsP ps
    CPVar _ -> id
    CPAny _ -> id
    CPLit _ -> id
    CPMixedLit _ _ _ -> id

-- a selection of the form superSelection matches (which a field selection
-- can also have)
refsSuper :: Maybe Id -> Id -> [(Id, Id)] -> [Ref] -> [Ref]
refsSuper mv d path =
    (RSuper mv d path :) . refsAll (\ (c, s) -> (RField (Just c) s :)) path

refsQ :: CQual -> [Ref] -> [Ref]
refsQ (CQGen _ p e) = refsP p . refsE e
refsQ (CQFilter e) = refsE e

refsDl :: CDefl -> [Ref] -> [Ref]
refsDl (CLValueSign (CDefT v _ _ [CClause [] [] e]) [])
    | Just (d, path@(_:_)) <- superSelection e = refsSuper (Just v) d path
refsDl (CLValueSign d qs) = refsD d . refsAll refsQ qs
refsDl (CLValue _ cs qs) = refsAll refsC cs . refsAll refsQ qs
refsDl (CLMatch p e) = refsP p . refsE e

refsD :: CDef -> [Ref] -> [Ref]
refsD (CDef _ _ cs) = refsAll refsC cs
refsD (CDefT _ _ _ cs) = refsAll refsC cs

refsS :: CStmt -> [Ref] -> [Ref]
refsS (CSBindT p me _ _ e) = refsP p . maybe id refsE me . refsE e
refsS (CSBind p me _ e) = refsP p . maybe id refsE me . refsE e
refsS (CSletseq ds) = refsAll refsDl ds
refsS (CSletrec ds) = refsAll refsDl ds
refsS (CSExpr me e) = maybe id refsE me . refsE e

refsMS :: CMStmt -> [Ref] -> [Ref]
refsMS (CMStmt s) = refsS s
refsMS (CMrules e) = refsE e
refsMS (CMinterface e) = refsE e
refsMS (CMTupleInterface _ es) = refsAll refsE es

refsR :: CRule -> [Ref] -> [Ref]
refsR (CRule _ me qs e) = maybe id refsE me . refsAll refsQ qs . refsE e
refsR (CRuleNest _ me qs rs) =
    maybe id refsE me . refsAll refsQ qs . refsAll refsR rs
