module TypeCheck(cTypeCheck,
                 cCtxReduceDef, cCtxReduceIO,
                 topExpr,
                 qualifyClassDefaults,
                 CATFCache, mergeCATFCaches
                ) where

import Data.List
import Data.Maybe(catMaybes)
import Data.Monoid(Any(..))
import Data.Functor.Identity(Identity(..))
import Control.Applicative(Const(..))
import Control.Monad(when)
import qualified Data.Map as M
import qualified Data.Set as S

import PFPrint
import Position(Position)
import Id
import Error(internalError, EMsg, WMsg, ErrMsg(..),
             ErrorHandle, bsErrorNoExit, bsErrorUnsafe, bsWarning,
             bsWarningsAndErrors)
import ContextErrors
import Flags(Flags, enablePoisonPills, allowIncoherentMatches)
import CSyntax
import CType(getArrows, splitTAp, isTConArrow, isTConPair)
import PreIds(idPrimUnit)
import PoisonUtils
import Undefined(UndefKind(..))
import Type
import Subst
import SolvedBinds
import TIMonad
import TCMisc
import TCheck
import CtxRed
import SymTab
import Assump
import CSubst(cSubstN)
import CFreeVars(getFVC, getFTCC)
import Util(separate, apFst, quote)

cTypeCheck :: ErrorHandle -> Flags -> SymTab -> CPackage ->
             IO (CPackage, Bool, S.Set Id, CATFCache)
cTypeCheck errh flags symtab (CPackage name exports imports impsigs fixs defns includes) = do
    (typecheckedDefns, typeWarns, usedPkgs, haveErrors, atfCache) <- tiDefns errh symtab flags defns

    -- Issue type warnings
    when (not (null typeWarns)) $
        bsWarning errh (dropRepeatedHoleReports typeWarns)

    return (CPackage name exports imports impsigs fixs typecheckedDefns includes,
            haveErrors,
            usedPkgs,
            atfCache)


-- type check top-level definitions in parallel (since they are independent)
tiDefns :: ErrorHandle -> SymTab -> Flags -> [CDefn] ->
           IO ([CDefn], [WMsg], S.Set Id, Bool, CATFCache)
tiDefns errh s flags ds = do
  let ai = allowIncoherentMatches flags
  let checkDef d = (defErr, warns, usedPkgs, atfCache)
        where ti_res = runTI flags ai s $ tiOneDef d
              (warns, usedPkgs, atfCache) = (tiWarnings ti_res, tiUsedPackages ti_res, tiATFCache ti_res)
              defErr = case tiResult ti_res of
                          (Left emsgs)  -> Left emsgs
                          (Right cdefn) -> rmFreeTypeVars cdefn
  let (checks, wss, pkgss, atfCaches) = unzip4 (map checkDef ds)
  let (errors, ds') = apFst concat $ separate checks
  let have_errors = not (null errors)
  let mkErrorDef (Left _)  (CValueSign (CDef i t _)) = Just (mkPoisonedCDefn i t)
      mkErrorDef (Left _)  (Cclass {}) = Nothing
      mkErrorDef (Left _)  (CValue {}) = Nothing -- Can't recover from missing signature error.
      mkErrorDef (Left _)  d = internalError ("tiDefns - not CValueSign or Cclass: " ++ ppReadable d)
      mkErrorDef (Right _) _ = Nothing
  let error_defs = catMaybes (zipWith mkErrorDef checks ds)
  let (double_error_msgs, error_defs') =
          apFst concat $ separate $ map (\(x,_,_,_) -> x) (map checkDef error_defs)
  -- Accumulate all used packages (only from the first round, poison pills don't use new symbols)
  let allUsedPkgs = S.unions pkgss
  let mergedATFCache = foldl mergeCATFCaches M.empty atfCaches
  -- XXX: we give up - some type signatures are bogus
  when ((not (null double_error_msgs)) || (have_errors && not (enablePoisonPills flags))) $
      -- the underlying error should be in errors; the typed holes of the
      -- definitions that were checked are reported with the errors
      bsWarningsAndErrors errh (typedHoleReports (concat wss)) [] (nub errors)
  when (have_errors && enablePoisonPills flags) $ bsErrorNoExit errh errors
  return (ds' ++ error_defs', concat wss, allUsedPkgs, have_errors, mergedATFCache)

nullAssump :: [Assump]
nullAssump = []

tiOneDef :: CDefn -> TI CDefn
tiOneDef d@(CValueSign (CDef i t s)) = do
        --trace ("TC " ++ ppReadable i) $ return ()
        (rs, ~(CLValueSign d' _)) <- tiExpl nullAssump (i, t, s, [])
        checkTopPreds (Just i) d rs
        s <- getSubst'
        clearSubst
        reportTypedHoles (CValueSign (apSub s d'))
tiOneDef d@(Cclass incoh cps ik is fd ats fs) = do
    let -- we can assume that the current class is available, so make it
        -- as a pred
        ts :: [CType]
        ts = map cTVar is -- XXX no kind?
        this_p :: CPred
        this_p = CPred (CTypeclass (iKName ik)) ts
        tiF :: CField -> TI CField
        tiF f@(CField { cf_default = [] }) = return f
        tiF f@(CField fid _ (CQType fps fty) fcs _) = do
          let -- we don't need to include the superclasses ("cps")
              fps' = [this_p] ++ fps
              fqt' = CQType fps' fty
          (rs, ~(CLValueSign (CDefT _ _ _ fcs') _))
               <- tiExpl nullAssump (fid, fqt', fcs, [])
          checkTopPreds (Just fid) fid rs
          -- the checked default is not kept (see below), so a typed hole
          -- in it is reported here, with the type it has in the class
          when (any hasTypedHole fcs') $ do
              s <- getSubst'
              reportHoles (typedHoles (apSub s fcs'))
          clearSubst
          return (f { cf_default = fcs' })
    fs' <- mapM tiF fs
    -- XXX We could return the mangled typechecked clauses here if
    -- XXX * we typecheck Cclass first and re-insert into the symt
    -- XXX * typecheck the rest of the pkg (which may use those defaults)
    -- XXX   and have "tiExpl" of structs not re-typecheck defaults
    -- XXX * have "genSign" use the symt containing the typechecked defaults
    -- XXX Until then, "genSign" inserts qualifiers, to preserve the scope
    -- traceM ("Cclass: " ++ ppReadable fs')
    return d
tiOneDef d@(CValue i s) = errorAtId ENoTopTypeSign i
tiOneDef d = return d

-- Report the type inferred for each typed hole ("__") in a typechecked
-- definition, and demote the holes to ordinary dont-care values so that
-- later stages treat them exactly like "_".  The caller has applied the
-- final substitution of the definition.
reportTypedHoles :: CDefn -> TI CDefn
reportTypedHoles (CValueSign (CDefT i vs qt cs)) | any hasTypedHole cs = do
    reportHoles (typedHoles cs)
    return (CValueSign (CDefT i vs qt (demoteTypedHoles cs)))
-- nearly every definition has no hole and is returned as it is
reportTypedHoles d = return d

-- A type that is still not determined is printed with a generated name
-- ("a__"), as in other messages.  The types are renamed together, so
-- that one name is one type in all the reports of a definition.
reportHoles :: [(Position, Type)] -> TI ()
reportHoles hs =
    let (poss, ts) = unzip hs
    in  mapM_ twarn [ (pos, WTypedHole (pfpString t) (holeTypeQuery t))
                    | (pos, t) <- zip poss (niceTypes ts) ]

isHoleReport :: WMsg -> Bool
isHoleReport (_, WTypedHole {}) = True
isHoleReport _ = False

-- the reports of typed holes among the warnings of a package
typedHoleReports :: [WMsg] -> [WMsg]
typedHoleReports = dropRepeatedHoleReports . filter isHoleReport

-- An expression can be typechecked more than once (a default of a struct
-- field in each place that uses it, an assignment target that is copied
-- for its read and its write), and its typed hole is then reported each
-- time.  Equal reports are shown once.
dropRepeatedHoleReports :: [WMsg] -> [WMsg]
dropRepeatedHoleReports ws
    | not (any isHoleReport ws) = ws  -- nearly always
    | otherwise = dropSeen S.empty ws
  where dropSeen _ [] = []
        dropSeen seen (w@(pos, WTypedHole t _) : rest)
            | (pos, t) `S.member` seen = dropSeen seen rest
            | otherwise = w : dropSeen (S.insert (pos, t) seen) rest
        dropSeen seen (w : rest) = w : dropSeen seen rest

hasTypedHole :: CClause -> Bool
hasTypedHole = getAny . getConst . holesInClause (\ _ _ -> Const (Any True))

-- the position and the type of each hole, in source order
typedHoles :: [CClause] -> [(Position, Type)]
typedHoles =
    getConst . traverse (holesInClause (\ pos t -> Const [(pos, t)]))

demoteTypedHoles :: [CClause] -> [CClause]
demoteTypedHoles =
    runIdentity .
    traverse (holesInClause (\ pos t -> Identity (CAnyT pos UDontCare t)))

-- Where a typed hole can be in typechecked code: "h" is applied to the
-- position and the type of each hole, in source order.  This is the one
-- list of these places; the three functions above use it to test for a
-- hole, to collect the holes and to demote them.  Only the constructors
-- that survive typechecking have parts to visit (compare "getFreeE"
-- below, which fails on any other constructor).
holesInClause :: (Applicative f) =>
                 (Position -> Type -> f CExpr) -> CClause -> f CClause
holesInClause h (CClause ps qs e) =
    CClause ps <$> traverse (holesInQual h) qs <*> holesInExpr h e

holesInQual :: (Applicative f) =>
               (Position -> Type -> f CExpr) -> CQual -> f CQual
holesInQual h (CQGen t p e) = CQGen t p <$> holesInExpr h e
holesInQual h (CQFilter e) = CQFilter <$> holesInExpr h e

holesInDefl :: (Applicative f) =>
               (Position -> Type -> f CExpr) -> CDefl -> f CDefl
holesInDefl h (CLValueSign (CDefT i vs qt cs) qs) =
    (\ cs' qs' -> CLValueSign (CDefT i vs qt cs') qs') <$>
        traverse (holesInClause h) cs <*> traverse (holesInQual h) qs
holesInDefl _ d = pure d

holesInRule :: (Applicative f) =>
               (Position -> Type -> f CExpr) -> CRule -> f CRule
holesInRule h (CRule rps mi qs e) =
    CRule rps <$> traverse (holesInExpr h) mi
              <*> traverse (holesInQual h) qs <*> holesInExpr h e
holesInRule h (CRuleNest rps mi qs rs) =
    CRuleNest rps <$> traverse (holesInExpr h) mi
                  <*> traverse (holesInQual h) qs
                  <*> traverse (holesInRule h) rs

holesInExpr :: (Applicative f) =>
               (Position -> Type -> f CExpr) -> CExpr -> f CExpr
holesInExpr h (CAnyT pos UHole t) = h pos t
holesInExpr h (Cletseq ds e) =
    Cletseq <$> traverse (holesInDefl h) ds <*> holesInExpr h e
holesInExpr h (Cletrec ds e) =
    Cletrec <$> traverse (holesInDefl h) ds <*> holesInExpr h e
holesInExpr h (CApply f es) =
    CApply <$> holesInExpr h f <*> traverse (holesInExpr h) es
holesInExpr h (CTaskApplyT f t es) =
    (\ f' es' -> CTaskApplyT f' t es') <$>
        holesInExpr h f <*> traverse (holesInExpr h) es
holesInExpr h (CConT ti ci es) = CConT ti ci <$> traverse (holesInExpr h) es
holesInExpr h (CStructT t fs) =
    CStructT t <$> traverse (traverse (holesInExpr h)) fs
holesInExpr h (Crules sps rs) = Crules sps <$> traverse (holesInRule h) rs
holesInExpr h (CTApply e ts) = (\ e' -> CTApply e' ts) <$> holesInExpr h e
holesInExpr h (CmoduleVerilogT t m ui c r ses fs sch ps) =
    (\ m' ses' -> CmoduleVerilogT t m' ui c r ses' fs sch ps) <$>
        holesInExpr h m <*> traverse (traverse (holesInExpr h)) ses
-- the remaining constructors that survive typechecking have no parts
-- (CVar, CLit, CLitT, CSelectT, CForeignFuncCT, Cattributes, CAny,
-- and CAnyT for an ordinary dont-care)
holesInExpr _ e = pure e

-- The type of a typed hole as a bloogle type query (see -bloogle-db).
-- A bloogle database holds types as "bo2bloogle" prints them, whatever
-- the syntax of the source file: names without a package, and each
-- application, function and tuple in parentheses.  Type variables are
-- renamed in order, so that equal queries are run once.  A type that is
-- not determined at all has no query: every library value matches it.
holeTypeQuery :: Type -> Maybe String
holeTypeQuery (TVar _) = Nothing
holeTypeQuery t = query t
  where
    names = zip (tv t) [ 't' : show n | n <- [(1 :: Int) ..] ]
    query (TVar v) = lookup v names
    query (TCon (TyCon i _ _)) | i == idPrimUnit = Just "()"
                               | otherwise = Just (getIdBaseString i)
    query (TCon (TyNum n _)) = Just (show n)
    query ty@(TAp (TAp (TCon c@(TyCon {})) _) _)
        | isTConArrow c = let (as, r) = getArrows ty
                          in  parts " -> " (as ++ [r])
        | isTConPair c = parts ", " (tupleParts ty)
    query ty@(TAp _ _) = let (f, as) = splitTAp ty in parts " " (f : as)
    -- a type-level string, or a type that checked code does not have
    query _ = Nothing
    parts s ts = do qs <- mapM query ts
                    return ("(" ++ intercalate s qs ++ ")")
    tupleParts (TAp (TAp (TCon c@(TyCon {})) a) b)
        | isTConPair c = a : tupleParts b
    tupleParts ty = [ty]

-- Force the substitution to make sure we don't drag around cruft.
getSubst' :: TI Subst
getSubst' = do
        s <- getSubst
        if s == s then return s else internalError "TypeCheck.getSubst': s /= s (WTF!?)"

-- Any predicates at the top level should be reported as an error
checkTopPreds :: (HasPosition a, PPrint a) => Maybe Id -> a -> [VPred] -> TI ()
checkTopPreds _ _ [] = return ()
checkTopPreds mid a ps = do
    -- reduce the predicates as much as possible
    (ps', ls) <- satisfy [] ps
    if null ps' then
        -- they shouldn't reduce away completely
        internalError ("checkTopPreds " ++ ppReadable (a, ps))
     else do
        addExplPreds []  -- add en empty context
        handleContextReduction mid (getPosition a) ps'

-- typecheck an expression as a top-level object
-- returning any unsatisfied preds
topExpr :: CType -> CExpr -> TI ([VPred], CExpr)
topExpr td e = do
  (ps, e') <- tiExpr [] td e
  (ps', sbs0) <- satisfy [] ps
  sbs <- warnTransitiveIncoherent sbs0
  s <- getSubst
  let rec_defls    = getRecursiveDefls sbs
      nonrec_defls = getNonRecursiveDefls sbs
  -- Generate code: nonrec outside (letseq), rec inside (letrec)
  return (apSub s (ps', cLetSeq nonrec_defls $ cLetRec rec_defls e'))

------

qualifyClassDefaults :: ErrorHandle -> SymTab -> [CDefn] -> [CDefn]
qualifyClassDefaults errh symt ds =
    let
        mkCQual c =
            case (findCon symt c) of
              Just [ConInfo { ci_assump = (qc :>: _) }] -> (c, qc)
              Just ds ->
                  let msg = "The signature file generation for typeclass " ++
                            "defaults cannot disambiguate the constructor " ++
                            quote (getIdString c) ++ ".  Perhaps adding " ++
                            "a package qualifier will help."
                  in  bsErrorUnsafe errh [(getPosition c, EGeneric msg)]
              Nothing ->
                  -- it could be a struct/interface (or an alias of one?)
                  case (findType symt c) of
                    Just (TypeInfo (Just qc) _ _ _ _) -> (c, qc)
                    _ -> internalError ("qualifyClassDefaults: " ++
                                        "constructor not found: " ++
                                        ppReadable c)
        mkTQual t =
            case (findType symt t) of
              Just (TypeInfo (Just qt) _ _ _ _) -> (t, qt)
              Just (TypeInfo Nothing _ _ _ _) ->
                  internalError ("qualifyClassDefaults: " ++
                                 "unexpected numeric or string type: " ++ ppReadable t)
              Nothing -> internalError ("qualifyClassDefaults: " ++
                                        "type not found: " ++ ppReadable t)
        mkVQual v =
            case (findVar symt v) of
              Just (VarInfo _ (qv :>: _) _ _) -> (v, CVar qv)
              -- an unbound "__" is a typed hole, reported where the class
              -- is typechecked; an importing package gets a dont-care
              Nothing | isTypedHoleId v -> (v, anyExprAt (getPosition v))
              Nothing -> internalError ("qualifyClassDefaults: " ++
                                        "var not found: " ++ ppReadable v)
        qualDef (Cclass incoh cps ik is deps ats fs) =
            let qualField (CField fi fps fqt fdefaults foqt) =
                    let (csets, vsets) = unzip $ map getFVC fdefaults
                        cset = S.unions csets
                        vset = S.unions vsets
                        tset = S.unions (map getFTCC fdefaults)
                        -- make the mappings
                        cmap = M.fromList (map mkCQual (S.toList cset))
                        vmap = M.fromList (map mkVQual (S.toList vset))
                        tmap = M.fromList (map mkTQual (S.toList tset))
                        -- substitute into the clauses
                        fdefaults' = cSubstN (tmap,cmap,vmap,M.empty) fdefaults
                    in  (CField fi fps fqt fdefaults' foqt)
            in  (Cclass incoh cps ik is deps ats (map qualField fs))
        qualDef d = d
    in
        map qualDef ds

------

-- remove free type variables from toplevel definitions:
--  - substitute vars of kind * with ()
--  - report unknown size on remaining free vars of kind #
-- crash on free type variables of other kinds (presumed typecheck bug)
rmFreeTypeVars :: CDefn -> Either [EMsg] CDefn
rmFreeTypeVars defn
    | null typeVars = Right defn
    | not (null unresolvedTypeVarsNum) = Left msgs
    | null typeVarsBad =
        Right (apSub substitution defn)
    | otherwise = internalError ("Typecheck.rmFreeD: toplevel type vars with" ++
                                 " kind neither * nor #:\n" ++
                                 ppReadable [(var, kind var) | var <- typeVarsBad] ++
                                 ppReadable defn)
    where typeVars = getFree defn
          (unresolvedTypeVarsNum, typeVars') = partition ((== KNum) . kind) typeVars
          (typeVarsStar, typeVarsBad) = partition ((== KStar) . kind) typeVars'
          substitution = mkSubst (zip typeVarsStar (repeat tPrimUnit))
          msgs = [(getPosition var, EUnknownSize) | var <- unresolvedTypeVarsNum]

-- get free type variables and hints about unknown size bit vectors
getFree :: CDefn -> [TyVar]
getFree (CValueSign (CDefT i vs qt cs)) = concatMap (getFreeC vs) cs
getFree d = []

getFreeC :: [TyVar] -> CClause -> [TyVar]
getFreeC vs (CClause ps qs e) = concatMap (getFreeQ vs) qs ++ getFreeE vs e

getFreeQ :: [TyVar] -> CQual -> [TyVar]
getFreeQ vs (CQGen t p e) = getFreeT vs t ++ getFreeE vs e
getFreeQ vs (CQFilter e) = getFreeE vs e

getFreeE :: [TyVar] -> CExpr -> [TyVar]
--getFreeE vs (CLam i e) = getFreeE vs e
--getFreeE vs (CLamT i _ e) = getFreeE vs e
getFreeE vs (Cletseq ds e) = concatMap (getFreeD vs) ds ++ getFreeE vs e
getFreeE vs (Cletrec ds e) = concatMap (getFreeD vs) ds ++ getFreeE vs e
getFreeE vs (CSelectT ti i) = []
getFreeE vs (CConT t i es) = concatMap (getFreeE vs) es
--getFreeE vs (Ccase _ _ _) =
getFreeE vs (CStructT t fs) = getFreeT vs t ++ concatMap (getFreeE vs . snd) fs
getFreeE vs e@(CAny {}) = []
getFreeE vs e@(CVar _) = []
getFreeE vs e@(CApply f es) = getFreeE vs f ++ concatMap (getFreeE vs) es
-- task application is the same as a normal application here
-- except checking the type for free variables (as CmoduleVerilogT does)
getFreeE vs e@(CTaskApplyT f t es) = getFreeT vs t ++ getFreeE vs f ++ concatMap (getFreeE vs) es
getFreeE vs e@(CLit _) = []
--getFreeE vs (CBinOp _ _ _) =
--getFreeE vs (CHasType _ _) =
--getFreeE vs (Cif _ _ _ _) =
--getFreeE vs (Csub _ _) =
getFreeE vs (Crules _ rs) = concatMap (getFreeR vs) rs
getFreeE vs (CTApply e ts) = getFreeE vs e ++ concatMap (getFreeT vs) ts
--getFreeE vs (CmoduleVerilog e _ _ _ ses _ _ _) =
getFreeE vs (CmoduleVerilogT t e es _ _ ses _ _ _) =
   getFreeT vs t ++ getFreeE vs e ++ concatMap (getFreeE vs . snd) ses
--getFreeE vs (CForeignFuncC _ cqt) =
getFreeE vs (CForeignFuncCT _ t) = getFreeT vs t
getFreeE vs e@(CLitT t _) = getFreeT vs t
getFreeE vs e@(CAnyT _ _ t) = getFreeT vs t
getFreeE vs e@(Cattributes _) = []
getFreeE vs e = internalError ("TypeCheck.getFreeE: " ++ ppReadable e ++ "\nshowing " ++ show e )

getFreeD :: [TyVar] -> CDefl -> [TyVar]
getFreeD vs (CLValueSign (CDefT i vs' qt cs) qs) =
        let vs'' = vs' ++ vs
        in  getFreeQT vs'' qt ++ concatMap (getFreeC vs'') cs ++ concatMap (getFreeQ vs) qs
getFreeD vs _ = internalError "TypeCheck.getFreeD: not CLValueSign"

getFreeT :: [TyVar] -> CType -> [TyVar]
getFreeT vs (TVar v) | v `notElem` vs = [v]
getFreeT vs (TAp t1 t2) = getFreeT vs t1 ++ getFreeT vs t2
getFreeT vs t = []

getFreeQT :: [TyVar] -> CQType -> [TyVar]
getFreeQT vs (CQType ps t) = getFreeT vs t                -- XXX ps

getFreeR :: [TyVar] -> CRule -> [TyVar]
getFreeR vs (CRule _ mi qs e) = getFreeME vs mi ++ concatMap (getFreeQ vs) qs ++ getFreeE vs e
getFreeR vs (CRuleNest _ mi qs rs) = getFreeME vs mi ++ concatMap (getFreeQ vs) qs ++ concatMap (getFreeR vs) rs

getFreeME :: [TyVar] -> Maybe CExpr -> [TyVar]
getFreeME vs Nothing = []
getFreeME vs (Just e) = getFreeE vs e
