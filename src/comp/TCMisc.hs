{-# LANGUAGE PatternGuards #-}
module TCMisc(
        splitF, satisfyFV, satisfy,
        satisfyStream, satisfyFVStream, batchSolveNumericPreds,
        reducePred, Reduction(..),
        reducePredsAggressive, SolveResult(..), expTFun, expTConPred,
        findAssump, mkQualType, convTyAppArgs, closeFD, niceTypes,
        unifyFnFrom, unifyFnTo, unifyFnFromTo,
        mkSchemeNoBVs, rmPatLit, rmQualLit, expandSynN, normT, expandFullType,
        unify, unifyNoEq,
        mkVPred, mkVPredNoNewPos, mkVPredFromPred, toPredWithPositions, toPred,
        defaultClasses,
        checkForAmbiguousPreds,
        propagateFunDeps, isReduciblePred, findFunDepConflict,
        warnTransitiveIncoherent,
        hasRealFunDeps, soundFDRows, soundPreClassFDRows, isSoundATF,
        probeCoherentGivenImprovement, enterEqScope,
        ownTyVars, polyFieldScheme, polyPatVars, instantiateStructType,
        forallScheme, dictTypeToPred
              ) where

import Data.Char(isDigit, isSpace)
import Data.Maybe
import Data.List
import Control.Monad(foldM, when, zipWithM)
import qualified Data.Map as M
import qualified Data.Set as S
import qualified EquivalenceClass as EC
import System.IO.Unsafe(unsafePerformIO)

import Util
import Eval(deepseq)
import PFPrint
import Position
import CType
import FStringCompat(mkFString)
import Id
import Error(internalError, EMsg, ErrMsg(..))
import Flags(Flags, useProvisoSAT)
import Type
import TypeOps(isPrimTFunName)
import Subst
import Assump
import Scheme
import SolvedBinds
import Unify
import Pred
import SATPred
import TIMonad
import PreIds
import StdPrel(isPreClass, mkNumInstBody, clsTypeEq, isInjectiveTyCon)
import CSyntax(CExpr(..), CPat(..), CQual(..), CLiteral(..),
               cTApply, cVApply)
import Literal
import IntLit
import SymTab
import MakeSymTab(convCQTypeWithAssumps, convCTypeWithKind)
import PreStrings(sAcute, fsUnderscore)
import IOUtil(progArgs)
import Debug.Trace

-------

useLegacyInstIndex :: Bool
useLegacyInstIndex = elem "-legacy-inst-index" progArgs

-- Restore the legacy instance-resolution policy: an instance whose input
-- positions match but whose fundep-determined positions conflict is skipped
-- (allowing a later, less specific instance to be selected), and a coherent
-- match whose context is not yet satisfied is discarded and retried instead
-- of being committed.  The check for whether an earlier instance may still
-- capture a predicate (earlierInstanceMayCapture) is not restored: it
-- ignores which type variables are bound, with or without the flag.
legacyDeferInstances :: Bool
legacyDeferInstances = elem "-legacy-defer-instances" progArgs

doRTrace :: Bool
doRTrace = elem "-trace-type" progArgs
rtrace :: String -> a -> a
rtrace s x = if doRTrace then traces s x else x

doTraceSatisfy :: Bool
doTraceSatisfy = elem "-trace-tc-satisfy" progArgs

satTrace :: String -> a -> a
satTrace s x = if doTraceSatisfy then traces s x else x

satTraceM :: Monad m => String -> m ()
satTraceM s = when (doTraceSatisfy) $ traceM s

doTraceReducePred :: Bool
doTraceReducePred = elem "-trace-tc-reducepred" progArgs
rpTrace :: String -> a -> a
rpTrace s x = if doTraceReducePred then traces s x else x

doVarTrace :: Bool
doVarTrace = elem "-trace-tcvar" progArgs

-------

type DVS = Maybe [TyVar]

splitF :: [TyVar] -> [VPred] -> ([VPred], [VPred])
splitF fs ps = partition (all (`elem` fs) . tv) ps

-------

-- The following "satisfy" functions take a list of predicates
-- ("es" of type [EPred]) which can be assumed to exist (that is, they
-- are the provided context in an explicitly-typed let-binding, and
-- the converted function will take in dictionaries for these
-- predicates).  And they take a list of predicates which were
-- inferred, and need to be solved.  And they return a list of any
-- unsolved predicates, and new definitions for dictionaries of any
-- predicates which were solved.  (The dictionaries are defined in
-- terms of existing dictionaries, such as the "es".)

-- "satisfy" and "satisfyFV" are verdict-complete: numeric residuals
-- are decided by the SAT solver, in one batch, before the residual
-- list is returned, so a caller may treat the result as final -- an
-- empty result means fully satisfied.  A caller that decides them
-- itself at a later point (tiExpl''' does so once per definition,
-- before defaulting) uses the "Stream" variants, which leave numeric
-- residuals unsolved.
-- The loops (sMany, satMany') do not call the solver.  It is called
-- where a result is judged or dropped at once, so that no numeric goal
-- is lost with it: in "sat" for a reduction that is not committable
-- (see solveNumericResiduals), and in "defaultClasses" for each
-- candidate.

-- Whether a partial reduction may be kept: Committable means the
-- instance choice is final -- a coherent match that no other
-- instance and no in-scope given could ever satisfy -- so the caller
-- may commit to the reduction instead of putting the predicate aside
-- to retry.  Incoherent is Provisional with its reason: the bindings
-- rest on an incoherent match, in the reduction itself or in the
-- context of its instance.  It is reported for a complete reduction
-- too, because an enclosing reduction must not be committed over it.
-- Unreduced means that there is no reduction: the predicate comes back
-- as it is.
-- The order is from most to least final (see satMany); Unreduced comes
-- first because it embeds no choice at all.
data Commitment = Unreduced
                | Committable
                | Provisional
                | Incoherent
                deriving (Eq, Ord)

-- The Commitment of a reduction that may not be committed, given the
-- Commitment of its context: the reason Incoherent is kept
notCommittable :: Commitment -> Commitment
notCommittable Incoherent = Incoherent
notCommittable _ = Provisional

-- The outcome of reducing one predicate (sat): the residual goals
-- that remain, with the bindings and substitution produced.
data SatResult = SatResult {
        satNeeded     :: [VPred],
        satBinds      :: SolvedBinds,
        satSubst      :: Subst,
        satCommitment :: Commitment
    }

-- The outcome of a reduction loop over many predicates (sMany,
-- satMany, reducePredsAggressive): the predicates that could not be
-- discharged, with the accumulated bindings and substitution.
data SolveResult = SolveResult {
        solveNeeded :: [VPred],
        solveBinds  :: SolvedBinds,
        solveSubst  :: Subst
    }

satisfy :: [EPred] -> [VPred] -> TI ([VPred], SolvedBinds)
satisfy es ps = satisfyX Nothing es ps

satisfyStream :: [EPred] -> [VPred] -> TI ([VPred], SolvedBinds)
satisfyStream es ps = satisfyXStream Nothing es ps

-- This version also takes a list of the variables from the
-- environment, which have been filtered for dependencies.  These
-- TyVars are used only in "genInsts" (in "reducePred") for numeric
-- classes in the StdPrel.  For example (Add x y (TVar v)) only turns
-- into (Add x y (TAdd x y)) if the "v" being replaced isn't in the
-- list of TyVars.
satisfyFV :: [TyVar] -> [EPred] -> [VPred] -> TI ([VPred], SolvedBinds)
satisfyFV vs es ps =
        satTrace ("satisfyFV " ++ ppReadable ps) $
        satisfyX (Just vs) es ps

satisfyFVStream :: [TyVar] -> [EPred] -> [VPred] -> TI ([VPred], SolvedBinds)
satisfyFVStream vs es ps =
        satTrace ("satisfyFVStream " ++ ppReadable ps) $
        satisfyXStream (Just vs) es ps

satisfyX :: DVS -> [EPred] -> [VPred] -> TI ([VPred], SolvedBinds)
satisfyX _   es [] = return ([], emptySBs)
satisfyX dvs es ps = do
        (rs, sbs) <- satisfyXStream dvs es ps
        -- decide the numeric residuals (see the contract above)
        s <- getSubst
        (rs', nsbs) <- batchSolveNumericPreds (apSub s es) rs
        return (rs', nsbs <++ sbs)

satisfyXStream :: DVS -> [EPred] -> [VPred] -> TI ([VPred], SolvedBinds)
satisfyXStream _   _  [] = return ([], emptySBs)
satisfyXStream dvs es ps = do
        -- satTraceM ("satisfy enter: " ++ ppString (dvs, ps))
-- it is not clear if applying the substitution here wins or not
        s0 <- getSubst
        eqSub <- getEqSubst
        SolveResult rs sbs s <- satisfy' dvs (apEqSub eqSub (apSub s0 es))
                                             (apEqSub eqSub (apSub s0 ps))
--      SolveResult rs sbs s <- satisfy' dvs es ps
        -- satTraceM ("satisfy exit: " ++ ppString (rs,sbs,s) ++ "\n")
        extSubst "satisfyX" s
        return $ (rs, apSub s sbs)

-- break up preds into those affected by a substitution and those not
-- in order to loop more efficiently in satisfy'
split_rs :: Subst -> [VPred] -> ([VPred], [VPred])
split_rs s' rs  = partition affected_pred rs
          -- should only be a few since classes are small
          -- and the substitution comes from a single reducePred
          -- or joinCtx (at the end)
    where changed_tv = getSubstDomain s'
          affected_var v = v `elem` changed_tv
          affected_pred r = any affected_var (tv r)

satisfy' :: DVS -> [EPred] -> [VPred] -> TI SolveResult
satisfy' dvs es ps = do
       (ps0, s0, sbs0) <- joinNeededCtxs ps
       -- satTraceM ("satisfy (join)' = " ++ ppString (ps0, sbs0, s0))
       result <- sMany dvs es [] sbs0 s0 ps0
       -- satTraceM ("satisfy (result)' = " ++ ppString result)
       return result
  where
        -- sMany
        -- Arguments:
        --   dvs - dependent vars, when attempting "last resort" satisfying
        --   es - given preds, which can be assumed for satisfying other preds
        --   rs - preds which we tried to satisfy but couldn't
        --   bs - bindings resulting from satisfying
        --   s  - substitution resulting from satisfying
        --   ps - the predicates to try satisfying
        -- Try satisfying each pred in "ps" in turn.  If "sat" reduces the
        -- pred via a committable coherent instance match (no other instance
        -- and no in-scope given could ever satisfy it), we commit: keep the
        -- bindings and substitution, continue with the residual goals in
        -- place of the pred.  If "sat" cannot reduce it entirely and the
        -- reduction is not committable (an incoherent match, or a given may
        -- yet discharge it), we ignore the result of "sat" and put the
        -- original predicate aside (in "rs") to retry.  If "sat" can reduce
        -- the pred entirely, we add the bindings and substitution to the
        -- current result.  If
        -- the subst gives us new information about any of the unsatisfied
        -- preds ("rs") then we attempt to solve those again (put them back
        -- in "ps") in case progress can be made with the new information.
        --
        -- Note that we do allow partial results from numeric typeclasses
        -- (but only when not attempting "last resort" satisfying, though
        -- is that condition even necessary?).
        --
        sMany :: DVS -> [EPred] -> [VPred] -> SolvedBinds -> Subst -> [VPred] ->
                 TI SolveResult
        sMany dvs es rs sbs s [] =
            {- satTrace ("sMany: rs=" ++ ppReadable rs) $ -} do
            (rs', s', sbs') <- joinNeededCtxs rs
            -- "rs'" already has "s'" applied, so the preds that the
            -- joins refined are found from their form before the joins
            let refined = S.fromList [ i | VPred i _ <- fst (split_rs s' rs) ]
                (changed_rs, unchanged_rs) =
                    partition (\ (VPred i _) -> i `S.member` refined) rs'
            if null changed_rs then do
                checkJoinCtxs "satisfy" rs s' rs'
                -- the loop is done; numeric residuals are NOT solved
                -- here -- the caller decides them (see the
                -- satisfy/satisfyStream contract above)
                return (SolveResult rs' (sbs' <++ sbs) (s' @@ s))
             else
                sMany (dvsSub s' dvs) (apSub s' es) unchanged_rs (sbs' <++ sbs) (s' @@ s) changed_rs
        sMany dvs es rs sbs s (p:ps) = do
            SatResult x_needed x_sbs x_s x_commit <- sat dvs es p
            -- satTrace ("sMany: sat=" ++ ppReadable (p, x_needed)) $ return ()
            case x_needed of
                -- a committable partial reduction: the instance choice is
                -- final, so commit it rather than retrying from scratch.
                -- (The committed pred is NOT added to "es": discharging a
                -- later equal pred against its dictionary would create a
                -- binding that references an earlier-merged binding, which
                -- the SolvedBinds merge order forbids; later equal preds
                -- simply reduce through the same instance again.)
                needed@(_:_) | x_commit == Committable && not (vpIsPreClass p) ->
                    let (changed_rs, unchanged_rs) = split_rs x_s rs
                    in  sMany (dvsSub x_s dvs) (apSub x_s es) unchanged_rs
                              (x_sbs <++ sbs) (x_s @@ s)
                              (apSub x_s (needed ++ changed_rs ++ ps))
                -- if the predicate failed to reduce away completely,
                -- put it aside and ignore its result,
                -- except when it's a numeric typeclass and we're not doing
                -- "last resort" satisfying
                (_:_) | not (vpIsPreClass p) || isJust dvs ->
                    sMany dvs es (p:rs) sbs s ps
                new_ps ->
                    if isNullSubst x_s then
                        sMany dvs es (new_ps ++ rs) (x_sbs <++ sbs) s ps
                    else do
                        let (changed_rs, unchanged_rs) = split_rs x_s rs
                        sMany (dvsSub x_s dvs) (apSub x_s es) (new_ps ++ unchanged_rs) (x_sbs <++ sbs) (x_s @@ s) (apSub x_s (changed_rs ++ ps))

expTConPred :: VPred -> TI [VPred]
expTConPred (VPred e (PredWithPositions (IsIn c ts) pos anc)) = do
        vsts <- mapM expTFun ts
        let (vss, ts') = unzip vsts
        return (VPred e (PredWithPositions (IsIn c ts') pos anc): concat vss)

-- Build a class predicate from a fully-applied ATF.  Given the ATF's
-- class, param indices, target index, the ATF arguments, and the type
-- to place at the target position, fills in fresh vars for any class
-- params not covered by the ATF.
mkATFClassPred :: String -> Type -> Id -> [Int] -> Int -> [Type] -> Type
               -> TI (Class, [Type])
mkATFClassPred tag posType clsId pIdxs tIdx atfArgs targetType = do
    cls <- findCls (CTypeclass clsId)
    let nParams = length (csig cls)
    freshVars <- mapM (\tv -> newTVar tag (kind tv) posType) (csig cls)
    let classArgs = [ if idx == tIdx then targetType
                      else case elemIndex idx pIdxs of
                            Just j  -> atfArgs !! j
                            Nothing -> freshVars !! idx
                    | idx <- [0..nParams-1] ]
    return (cls, classArgs)

-- Compute the transitive incoherence closure on a fully-merged SolvedBinds,
-- emitting a warning or error for each binding that becomes transitively incoherent.
-- Behaviour depends on the class annotation (allowIncoherent) of the depending bind:
--   incoherent (Just True)  -- suppress: the class explicitly allows incoherence
--   coherent   (Just False) -- error T0158: coherence promise violated
--   default    (Nothing)    -- error T0158 if -incoherent-instance-matches is off
--                           -- warn  T0158 if -incoherent-instance-matches is on
-- Uses the stored DirectIncoherence info for accurate position and root-cause message.
warnTransitiveIncoherent :: SolvedBinds -> TI SolvedBinds
warnTransitiveIncoherent sbs = do
    let sbs' = computeTransitiveIncoherent sbs
        newlyIncoherent = getIncoherentIds sbs' `S.difference` getIncoherentIds sbs
    mapM_ (diagnoseOne (bindTypes sbs') (directIncoherences sbs') (bindClasses sbs'))
          (S.toList newlyIncoherent)
    return sbs'
  where
    diagnoseOne typeMap diMap clsMap i = do
      ai <- getAllowIncoherent
      case M.lookup i clsMap >>= allowIncoherent of
        Just True -> return ()   -- incoherent class: suppress
        mallow    ->
          let msg = (pos, WTransitiveIncoherentMatch tStr rootPredStr rootInstStr)
          in  if fromMaybe ai mallow then twarn msg else err msg
      where
        t  = fromJustOrErr "warnTransitiveIncoherent: id not in bindTypes"
                           (M.lookup i typeMap)
        di = fromJustOrErr "warnTransitiveIncoherent: id not in directIncoherences"
                           (M.lookup i diMap)
        pos = diPos di
        (rootPredStr, rootInstStr) = let (np, ni) = niceTypes (diPred di, diInst di)
                                     in (pfpString np, pfpString ni)
        tStr = pfpString t

-- expand all type functions
expTFun :: Type -> TI ([VPred], Type)
-- Type function application: try to generate a class constraint so
-- the result gets bound when the class is resolved.
expTFun t0
  | let (f, as) = splitTAp t0,
    TCon (TyCon _ _ (TIatf { atf_class_id = clsId
                           , atf_param_idxs = pIdxs
                           , atf_target_idx = tIdx })) <- f,
    -- Don't attempt to expand partially applied type functions.
    length as == length pIdxs = do
        cls <- findCls (CTypeclass clsId)
        v <- newTVar "expTFun" (kind (csig cls !! tIdx)) t0
        (_, classArgs) <- mkATFClassPred "expTFun" t0 clsId pIdxs tIdx as v
        vps <- mkVPred (getPosition t0) $ mkPredWithPositions [] (IsIn cls classArgs)
        return (vps, v)
-- eliminate the identity type constructor.
expTFun (TAp (TCon (TyCon idId_ _ _)) t) | idId_ == idId = return ([], t)
expTFun (TAp f a) = do
        (vfs, f') <- expTFun f
        (vas, a') <- expTFun a
        return (vfs++vas, TAp f' a')
expTFun t = return ([], t)

-- This is faster than the old joinCtxs in the pathological case
-- where no contexts are found because we discover that with
-- an O (n log n) sort, instead of an O(n^2) scan
-- We sort by the class, the fundep pattern used and the compressed tyvars
-- More complex, so possibly less efficient than scanning
-- when a suitable match is found early in the list
-- Hopefully a good trade-off
-- XXX For efficiency, we should "join in parallel",
-- i.e. attempt to merge possible substitutions
-- so that we can handle more than one duplicate pred at once
joinCtxs :: Maybe Int -> [TyVar] -> [VPred] -> Maybe ([VPred], Subst, SolvedBind)
joinCtxs mMark bound_tyvars vps = listToMaybe (mapMaybe matchBlobs joined_blob_list)
  where blob_list = [((tyConOf c, n, boolCompress (map not bs) ts), (bs, vp)) |
                     vp@(VPred _ (PredWithPositions (IsIn c ts) _ _)) <- vps,
                     (n, bs) <- zip [0 :: Int ..] (funDeps c)]
        joined_blob_list = joinByFst blob_list
        matchPreds (bs, VPred i pp@(PredWithPositions (IsIn c ts) pos anc))
                   (_,  VPred i' _pp'@(PredWithPositions (IsIn _ ts') pos' anc')) = do
          let fds1 = boolCompress bs ts
              fds2 = boolCompress bs ts'
              allowJoin
                | name c == CTypeclass idTypeEq =
                    fds1 == fds2 || any isTVar fds1 || any isTVar fds2
                | otherwise = True
          if not allowJoin
            then Nothing
            else do
              -- we could try to capture and use numeric equalities here
              -- but that would require being on the TI monad,
              -- which doesn't seem worth it
              (s, []) <- mguScoped mMark bound_tyvars fds1 fds2
              let p'' = VPred i' (PredWithPositions (IsIn c ts') (pos' ++ pos) (anc' ++ anc))
                  rs  = p'':[ vp | vp@(VPred j _) <- vps, j /= i && j /= i']
                  pr = removePredPositions pp
                  b = (i, predToType (apSub s pr), CVar i')
                  sb = mkSolvedBind b False -- Joining equivalent predicates, not recursive
              return (rs, s, sb)
        -- uniquePairs because we need to try every possible pair of matching VPreds
        matchBlobs (_, bvps) = listToMaybe $ mapMaybe (uncurry matchPreds) $ uniquePairs bvps

-- This function is successful if the list of VPred is empty, indicating
-- that the pred was fully satisfied.  In which case, the bindings and subst
-- can be used freely.
-- If the list of VPred is non-empty, that means that we were able to reduce
-- the given VPred to the list of preds, and the bindings indicate how we got
-- there.  The subst may still be useful b/c it includes what we learned from
-- functional dependencies whether or not the VPred is satisfied "all the way"
--
-- sat corresponds to section 7.2 "Entailment" in the paper
-- Typing Haskell in Haskell
--
-- The Commitment in the result is only meaningful when the returned
-- [VPred] is non-empty (a partial reduction): Committable means the
-- reduction came from a coherent instance match that no other instance
-- and no in-scope given could ever satisfy, so the caller may commit to
-- it (keep the bindings and continue with the residual goals) instead of
-- putting the original predicate aside to retry.  Incoherent is also
-- meaningful for a complete reduction (see Commitment).  Unreduced is
-- returned with the predicate itself when it could not be reduced.
sat :: DVS -> [EPred] -> VPred -> TI SatResult
sat dvs ps p =
    satTrace ("sat: trying " ++ ppReadable p ++ " in " ++ ppReadable ps) $ do
    whole_stack <- getSatStack
    bound_tyvars <- getBoundTVs
    mMark <- getEqMark
    eqSub <- getEqSubst
    let IsIn p_cl p_tys = toPred p
        p_canon = apEqSub eqSub p
        recordATFs s_final
          | not (null ps) = return ()
          | otherwise = do
              hasLocalAssumps <- hasActiveExplPreds
              if hasLocalAssumps
                then return ()
                else
                  let resolvedTys = apSub s_final p_tys
                      nth idx xs
                          | idx < 0   = Nothing
                          | otherwise = case drop idx xs of
                                          (x : _) -> Just x
                                          []      -> Nothing
                  in sequence_
                       [ recordATFResult atfId paramArgs targetArg
                       | (TyCon atfId _ _, paramIdxs, targetIdx) <- assocTypes p_cl
                       , Just targetArg <- [nth targetIdx resolvedTys]
                       , null (tv targetArg)
                       , Just paramArgs <- [mapM (`nth` resolvedTys) paramIdxs]
                       , null (tv paramArgs)
                       , isSoundATF False p_cl paramIdxs targetIdx ]
    let canonStack = apEqSub eqSub whole_stack
        IsIn _ canonTys = toPred p_canon
        exactOnStack (EPred _ sp) =
            sp == toPred p_canon ||
            (isComm p_cl && sp == IsIn p_cl (commute canonTys))
        alreadyActiveEqOrNum =
            (isPreClass p_cl || name p_cl == CTypeclass idTypeEq) &&
            any exactOnStack canonStack
        lookfor_result :: Maybe (Bind, (Subst, [(Type,Type)]))
        -- I'm a little worried that matching against the whole_stack
        -- will have lexical scoping issues where p will match against
        -- something very "old", that it should not be able to "see"
        -- due to shadowing or something.  We are probably OK because
        -- the TIMonad is reset for each top-level definition.
        lookfor_result = lookfor mMark bound_tyvars p_canon canonStack
    if alreadyActiveEqOrNum
      then return (SatResult [p] emptySBs nullSubst Unreduced)
      else case lookfor_result of
      Just (b, (s, [])) ->
         -- tie the recursive knot!
         -- traces ("recursive knot: " ++ (ppString p) ++ " = " ++ (ppString lookfor_result))$
         case p of
           (VPred vp (PredWithPositions (IsIn cl tys) poss _))
            | (name cl) == (CTypeclass idBits)
               -> err (makeERecursiveBitsErrorMessage poss tys cl)
                  {-
                  internalError (
                                   "cl: " ++ (ppString cl) ++
                                   "\n\ntys: " ++ (ppString tys) ++
                                   "\n\npos: " ++ (ppString pos) ++
                                   "\n\nlf: " ++ (ppString lookfor_result) ++
                                   "\n\nvp: " ++ (ppString vp) ++
                                   "\n\nvp tys: " ++ (pfpString tys) ++
                                    ""
                                  )
                                  -}
           -- if we satisfy numeric or equality provisos recursively, we haven't proven them
           (VPred vp (PredWithPositions (IsIn cl _) poss _))
            | isPreClass cl || name cl == CTypeclass idTypeEq ->
                   return (SatResult [p] emptySBs nullSubst Unreduced)
           _ -> satTrace ("sat recursive: " ++ ppReadable (p, b, s)) $
                let sb = mkSolvedBind b True -- Found on stack, recursive
                in return (SatResult [] (fromSB sb) s Provisional)
      _ -> do
       let this_point :: TSSatElement
           this_point = (mkTSSatElement dvs ps p)
       incrementSatStack this_point
       let super_ps = apEqSub eqSub (concatMap bySuperE ps)
       return_val <- case lookfor mMark bound_tyvars p_canon super_ps of
         Just (b, (s, [])) -> do
             satTrace ("sat in super: " ++ ppReadable (p, concatMap bySuperE ps)) $ return ()
             let sb = mkSolvedBind b False -- Satisfied via superclass from source, not recursive
             return (SatResult [] (fromSB sb) s Provisional)
         -- we might introduce a numeric equality here, so try instance reduction first
         m_equals -> do
          -- if instance reduction fails, fall back to introducing an equality
          let fail msg =
                case m_equals of
                  Just (b, (s, num_eqs)) -> do
                    satTrace ("sat in super (num eq): " ++ ppReadable (p, concatMap bySuperE ps, num_eqs)) $ return ()
                    let VPred _ p_pwp = p
                    eq_ps <- concatMapM (eqToVPred (getPredAncestors p_pwp) (getVPredPositions p)) num_eqs
                    let isCyclicGoal pr =
                            exactOnStack (EPred (mkNumInstBody (predToType pr)) pr) ||
                            any (\(EPred _ sp) -> sp == pr) canonStack
                    if isNullSubst s && any (isCyclicGoal . apEqSub eqSub . toPred) eq_ps
                      then satTrace msg $ return (SatResult [p] emptySBs nullSubst Unreduced)
                      else do
                        let sb = mkSolvedBind b False -- From superclass, not recursive
                        (r0, eq_commit) <- satMany (dvsSub s dvs) (apSub s ps) [] (fromSB sb) s eq_ps
                        -- the equalities are numeric goals, and this result
                        -- is never committable: decide them here
                        SolveResult rs sbs s' <- solveNumericResiduals ps r0
                        return (SatResult rs sbs s' (notCommittable eq_commit))
                  Nothing -> satTrace msg $ return (SatResult [p] emptySBs nullSubst Unreduced)
          ai <- getAllowIncoherent
          x  <- reducePred ps dvs p
          case x of
            Nothing -> fail "sat unreduced"
            Just (Reduction qs sb us Nothing mpkg) ->
                satTrace ("sat calls satMany ") $ do
                (result, ctx_commit) <- satMany (dvsSub us dvs) (apSub us ps) [] (fromSB sb) us qs -- qs should have us applied already
                case result of
                  SolveResult [] sbs s_final -> do
                    recordPackageUse mpkg
                    when (ctx_commit /= Incoherent && S.null (getIncoherentIds sbs) && null (recursiveBinds sbs)) $
                      recordATFs s_final
                    return (SatResult [] sbs s_final (notCommittable ctx_commit))
                  SolveResult needed sbs s_final -> do
                    -- A coherent match whose context is not yet satisfied:
                    -- under ordered-clause fundep semantics no other
                    -- instance can ever satisfy this predicate, so the
                    -- choice is final and the caller may commit to it --
                    -- unless an in-scope given (which is not an instance)
                    -- could still discharge the predicate whole after
                    -- refinement, or the residual itself embeds a choice
                    -- that is not final ("ctx_commit").
                    commitment <-
                      if legacyDeferInstances || ctx_commit /= Committable
                      then return (notCommittable ctx_commit)
                      else do
                        stack_eps <- getAllSolvingExplPreds
                        let p_pred = apEqSub eqSub (apSub s_final (toPred p))
                            givens = apEqSub eqSub (concatMap bySuperE (ps ++ stack_eps))
                            -- Rigid variables of an in-scope given are fixed
                            -- until generalization, so unify against
                            -- bound_tyvars while allowing pending quantified
                            -- residuals; metavariable-headed goals can still
                            -- refine to match rigid givens.  At a numeric or
                            -- type-function position the guarded check
                            -- answers with an equality instead of failing,
                            -- so a given that can never equal the predicate
                            -- (unguarded check fails) is excluded first.
                            unifiable (EPred _ gp) =
                                predMayUnify Nothing [] p_pred gp &&
                                predMayUnify mMark bound_tyvars p_pred gp
                        return (if any unifiable givens
                                then Provisional else Committable)
                    if commitment == Committable
                      then do
                        recordPackageUse mpkg
                        return (SatResult needed sbs s_final commitment)
                      else do
                        -- The caller may put the predicate aside and
                        -- drop this reduction, so its numeric goals
                        -- are decided here first.
                        SolveResult needed' sbs' _ <-
                            solveNumericResiduals ps result
                        when (null needed') $ do
                            recordPackageUse mpkg
                            when (ctx_commit /= Incoherent && S.null (getIncoherentIds sbs') && null (recursiveBinds sbs')) $
                              recordATFs s_final
                        return (SatResult needed' sbs' s_final commitment)
            Just (Reduction qs sb us (Just (h@(IsIn c _))) mpkg) | fromMaybe ai (allowIncoherent c) ->
              satTrace ("sat calls satMany (incoherent) ") $ do
              (result0, _) <- satMany (dvsSub us dvs) (apSub us ps) [] (fromSB sb) us qs
              -- An incoherent match is used only when its context is
              -- fully discharged, so its numeric goals are decided
              -- here, before the full-or-partial test.
              result <- solveNumericResiduals ps result0
              case result of
                SolveResult ps@(_:_) sbs s_final -> return (SatResult ps sbs s_final Incoherent)
                SolveResult [] sbs s_final -> do
                  recordPackageUse mpkg
                  -- No recordATFs here: an incoherent match is an
                  -- information-dependent choice (context-, flag- and
                  -- import-order-dependent), so its ATF projection must
                  -- not be recorded where the .bo cache would deliver it
                  -- to importing compiles as if it were canonical.
                  let (vp_pred, inst_pred) = niceTypes (apSub s_final (toPred p, h))
                  let pos = getPosition $ getVPredPositions p
                  let VPred dictId _ = p
                      di = DirectIncoherence (apSub s_final (toPred p)) (apSub s_final h) pos
                      sbs' = addDirectIncoherence dictId di sbs
                  when (allowIncoherent c /= Just True) $
                    twarn (pos, WIncoherentMatch (pfpString vp_pred) (pfpString inst_pred))
                  return (SatResult [] sbs' s_final Incoherent)
            bad_match -> fail ("sat incoherent disallowed: " ++ ppReadable bad_match)
       decrementSatStack
       return return_val

makeERecursiveBitsErrorMessage :: [Position] -> [Type] -> Class -> EMsg
-- a somewhat hacky function which tries to come up with the best
-- error message possible
makeERecursiveBitsErrorMessage poss tys cl =
    let remove_tyvars :: Type -> Bool
        -- often TVars are compiler generated and not useful.
        remove_tyvars (TVar _) = False
        remove_tyvars _ = True
    in
    ((case poss of
            [] -> noPosition
            -- first position seems as good as any
            pos1:_ -> pos1 ),
         (ERecursiveBits
          (pfpString (name cl))
          (case (filter remove_tyvars tys) of
             [] -> pfpString tys
             [singleton] -> pfpString singleton
             list -> pfpString list)
         ))

-- make sure we've joined contexts "all the way"
checkJoinCtxs :: String -> [VPred] -> Subst -> [VPred] -> TI ()
checkJoinCtxs tag rs s rs' = do
  bound_tyvars <- getBoundTVs
  mMark <- getEqMark
  when (isJust (joinCtxs mMark bound_tyvars rs')) $
    internalError ("incomplete join (" ++ tag ++ "): " ++ ppReadable (rs, rs', s))

-- Batched proviso SAT solving over a whole list of numeric residuals,
-- instead of once per predicate per reduction attempt with a fresh
-- solver each time.  It is not called from the loops: its callers are
-- satisfyX, reducePredsAggressive', tiExpl''' (TCheck) and
-- solveNumericResiduals.  One fresh solver session serves each batch
-- (deliberately not kept between batches; see below), and each
-- predicate is proven from the givens alone (see the XXX below for
-- the scheme that also assumes the sibling residuals, which is not
-- used).  The queries of a batch share the session and the converted
-- terms; the givens are asserted again for each query (twice: the
-- converter first checks that the givens and the predicate have a
-- solution, then proves the predicate).
-- The outcome for a ground predicate does not depend on the givens,
-- so it is cached in the TI state and later batches do not ask again.
-- "Refuted" there means "not proven": the solver interface does not
-- tell a false predicate from one it cannot translate or decide.
batchSolveNumericPreds :: [EPred] -> [VPred] -> TI ([VPred], SolvedBinds)
batchSolveNumericPreds es rs = do
    flags <- getFlags
    let isNumVP (VPred _ (PredWithPositions (IsIn c _) _ _)) = isPreClass c
        nps = filter isNumVP rs
    if not (useProvisoSAT flags) || null nps
      then return (rs, emptySBs)
      else do
        proven_cache <- getNumProven
        refuted_cache <- getNumRefuted
        -- Solve and cache the normalized form (synonyms and associated
        -- type functions expanded), as the per-predicate code did: the
        -- SAT converters model an unexpanded application as an opaque
        -- uninterpreted term, losing its arithmetic meaning, and one
        -- logical predicate would otherwise occupy several cache keys.
        let normPred (IsIn c ts) = IsIn c <$> mapM normT ts
        nnps <- mapM (\ vp -> do p <- normPred (toPred vp)
                                 return (vp, p)) nps
        -- A fully ground numeric predicate's truth is context-free, so
        -- both cached outcomes are final: proven facts discharge without
        -- the solver, refuted facts stay residual without re-asking.
        let (hits, rest) =
                partition (\ (_, p) -> p `S.member` proven_cache) nnps
            (known_bad, misses) =
                partition (\ (_, p) -> p `S.member` refuted_cache) rest
            mkNumBind ((VPred w _), p) =
                let t = predToType p
                in  mkSolvedBind (w, t, mkNumInstBody t) False
            givens = [ p | EPred _ p <- es ]
            ground (_, p) = null (tv p)
            -- discharged preds are removed in place: the survivors keep
            -- their arrival order, which flows onward into retry order,
            -- inferred contexts, and error messages
            residualsWithout discharged =
                let ds = S.fromList [ i | ((VPred i _), _) <- discharged ]
                in  [ vp | vp@(VPred i _) <- rs, i `S.notMember` ds ]
            -- Prove each pending pred from the definition's givens, as
            -- the per-predicate code did.  Ground preds are closed
            -- arithmetic: they are queried with no assumptions at all,
            -- so their outcome is their truth -- cacheable in both
            -- directions.
            --
            -- XXX Passing the sibling residuals as additional
            -- assumptions (proving each pred from the givens plus the
            -- residuals that survive to the context) would let jointly-
            -- constrained sets discharge that individual queries
            -- cannot; it is sound with a shrinking assumption set, but
            -- empirically the extra assertions make later queries in
            -- the batch answer wrongly (Bug782_Div regressions even
            -- with a fresh session and a givens-only retry).  The root
            -- cause is unidentified -- static review found the
            -- per-query push/pop hygiene clean in both backends -- so
            -- it needs a solver-layer investigation first.
            loop st done [] = return (done, st)
            loop st done (x@(_, p):pend) = do
                let assums | ground x = []
                           | otherwise = givens
                (res, st') <- solvePred st assums p
                let ok = isJust res
                ok `seq` loop st' ((x, ok) : done) pend
        if null misses
          then return (residualsWithout hits,
                       foldr ((<++) . fromSB . mkNumBind) emptySBs hits)
          else do
            satTraceM ("proviso SAT batch: " ++ show (length misses) ++
                       " preds, " ++ show (length hits + length known_bad) ++
                       " cache hits")
            -- a fresh solver session per batch, living entirely within
            -- this one atomic IO block (solvePred push/pops around
            -- each query, so queries in the batch share converted
            -- terms).  The session is deliberately NOT kept between
            -- batches: the vendored Yices binding resets the whole
            -- library whenever any context is created, so a session
            -- may not outlive an evaluation window in which another
            -- one could be created -- confining it to a single block
            -- makes the one-live-context assumption hold by
            -- construction.  Only the ground verdict caches persist
            -- across batches, and they are solver-independent.
            -- For the same reason the types that the block reads are
            -- evaluated before it starts: an unevaluated type can hold
            -- a nested type-check run (see expandSynN) with a batch,
            -- and so a session, of its own.
            let used_givens = if all ground misses then [] else givens
                inputs = [ ts | IsIn _ ts <- map snd misses ++ used_givens ]
            let (solved_results, _) = inputs `deepseq` unsafePerformIO (do
                    st0 <- initSATPredState flags
                    loop st0 [] misses)
            let proven   = [ x | (x, True)  <- solved_results ]
                unproven = [ x | (x, False) <- solved_results ]
                new_proven  = [ p | x@(_, p) <- proven,   ground x ]
                -- an unproven ground pred can never become provable
                -- (its arithmetic is closed and it was queried with no
                -- assumptions)
                new_refuted = [ p | x@(_, p) <- unproven, ground x ]
                sbs = foldr ((<++) . fromSB . mkNumBind) emptySBs
                            (hits ++ proven)
            when (not (null new_proven && null new_refuted)) $
                addNumDecided new_proven new_refuted
            return (residualsWithout (hits ++ proven), sbs)

-- Decide the numeric goals of a reduction whose result is judged or
-- dropped at once.  "sMany" puts a predicate aside when its reduction
-- is partial and not committable, and the residual goals are dropped
-- with it; a goal that only the solver can prove would then never
-- reach a batch, and the predicate would stay unsolved.  The
-- reduction's substitution is applied to the goals as well as to the
-- givens ("satMany" does not consistently apply it).
solveNumericResiduals :: [EPred] -> SolveResult -> TI SolveResult
solveNumericResiduals es (SolveResult rs@(_:_) sbs s) = do
    (rs', nsbs) <- batchSolveNumericPreds (apSub s es) (apSub s rs)
    return (SolveResult rs' (nsbs <++ sbs) s)
solveNumericResiduals _ r = return r

joinNeededCtxs :: [VPred] -> TI ([VPred], Subst, SolvedBinds)
joinNeededCtxs = joinNeededCtxs' nullSubst emptySBs

joinNeededCtxs' :: Subst -> SolvedBinds -> [VPred] -> TI ([VPred], Subst, SolvedBinds)
joinNeededCtxs' s sbs ps = do
  bvs <- getBoundTVs
  mMark <- getEqMark
  case (joinCtxs mMark bvs ps) of
    Nothing ->
        return (ps, s, sbs)
    Just (ps', s', sb) ->
        let (changed_rs, unchanged_rs) = split_rs s' ps'
            rs' = (apSub s' changed_rs) ++ unchanged_rs
        in joinNeededCtxs' (s' @@ s) (fromSB sb <++ sbs) rs'

-- as we commit to substitutions, we extend the monad with them
-- we preserve them this far so we can efficiently decide which
-- preds to retry satisfying
--
-- Return values are similar to "sat" since they recursively call each other.
-- The Commitment is that of the least final choice that the result
-- embeds: Provisional for a partial reduction that "sat" did not find
-- committable, Incoherent for an incoherent match.  A caller that
-- commits its own reduction must not commit such a residual with it.
satMany :: DVS -> [EPred] -> [VPred] -> SolvedBinds -> Subst -> [VPred] ->
           TI (SolveResult, Commitment)
-- Heuristic: sort predicates so those with concrete type arguments are processed
-- before those with all-variable arguments.  This ensures fundep-producing
-- predicates (e.g. Bits (UInt 32) n) resolve type variables before
-- predicates that depend on those variables (e.g. Bits a n), avoiding
-- expensive scans of all instances for unresolvable predicates.
satMany dvs es rs_accum sbs s ps =
    satMany' Committable dvs es rs_accum sbs s (sortBy cmpPredConcreteness ps)
    where
        cmpPredConcreteness :: VPred -> VPred -> Ordering
        cmpPredConcreteness (VPred _ (PredWithPositions (IsIn _ ts1) _ _))
                            (VPred _ (PredWithPositions (IsIn _ ts2) _ _)) =
            compare (concreteness ts2) (concreteness ts1) -- higher first
        concreteness ts = length (filter (not . isTVar) ts)

satMany' :: Commitment -> DVS -> [EPred] -> [VPred] -> SolvedBinds -> Subst -> [VPred] ->
    TI (SolveResult, Commitment)
-- rs_accum is an accumulating parameter of "needed" VPreds
-- if satisfying fails these are returned (for error messages and ctxReduce)
-- cm is an accumulating parameter: the Commitment of the reductions so far
satMany' cm dvs es [] sbs s [] = return (SolveResult [] sbs s, cm)
satMany' cm dvs es rs_accum sbs s [] = do
  (final_rs, s', sbs') <- joinNeededCtxs rs_accum
  -- the loop is done; numeric residuals are NOT solved here -- the
  -- caller decides them (see the satisfy/satisfyStream contract
  -- above)
  return (SolveResult final_rs (sbs' <++ sbs) (s' @@ s), cm)
satMany' cm0 dvs es rs_accum sbs s (p:ps) = do
    -- this path always keeps partial reductions; the Commitment from
    -- "sat" is only recorded, for a caller that decides whether to
    -- commit the result
    SatResult x_needed x_sbs x_subst x_commit <- sat dvs es p
    let x = (x_needed, x_sbs, x_subst)
        -- A predicate that "sat" could not reduce embeds no choice: it
        -- stays an open goal.  This is decided from "x_commit" alone:
        -- looking into the residual predicates or into "x_sbs" would
        -- force work on results that may yet be discarded.
        cm | x_commit == Incoherent = Incoherent
           | null x_needed || x_commit == Unreduced = cm0
           | otherwise = max cm0 x_commit
    rtrace ("satMany: sat="++ ppReadable (p,x)) $ return ()
    case x of
        (needed@(_:_), sbs', s') ->
            -- If we are unable to satisfy "p", we add the "needed"
            -- preds to the "rs_accum" argument, potentially heading toward
            -- the "return Nothing" case above.
            -- We also accum the bindings to get from "p" to "needed".
            -- we keep growing the substitution because anything we
            -- have learned we can commit to
            --
            -- We apply the substitution to the "needed" preds because we
            -- encounted an example where they were unsubstituted and that
            -- prevented satisfying -- is this apSub just covering for an
            -- issue elsewhere (that should not have returned unsubst'd preds)?
            --
            -- Since we apply "s" to "needed", we also apply it to the not-yet-
            -- processed preds "ps".
            rtrace ("satMany Right: " ++ ppReadable needed) $
            satMany' cm dvs es ((apSub s' needed) ++ rs_accum) (sbs' <++ sbs) (s' @@ s) (apSub s' ps)
        ([], sbs', s') ->
            -- If p is satisfied, we "drop" it, but add its binding and
            -- substitution.
            if isNullSubst s' then
                -- Straight-up drop it
                rtrace ("satMany Left True") $
                satMany' cm dvs es rs_accum (sbs' <++ sbs) s ps
            else do
              let (changed_rs, unchanged_rs) = split_rs s' rs_accum
              if null changed_rs then
                 -- no impact on accumulated predicates
                 rtrace ("satMany Left False True") $
                 satMany' cm dvs es rs_accum (sbs' <++ sbs) (s' @@ s) (apSub s' ps)
               else
                -- Drop it, but try from the beginning again to see if any of
                -- the accumulated rs's can now be
                -- satisfied in the New State Of The World.  This might lead to
                -- horrible running time in the worst case.
                -- Re-sort via satMany since we have a fresh predicate list.
                rtrace ("satMany Left False False") $ do
                let rs' = (apSub s' changed_rs) ++ unchanged_rs
                (rs'', s1, sbs1) <- joinNeededCtxs rs'
                let s2 = s1 @@ s'
                (r, cm') <- satMany (dvsSub s2 dvs) (apSub s2 es) [] (sbs1 <++ sbs' <++ sbs)
                                    (s2 @@ s) (rs'' ++ apSub s2 ps)
                return (r, max cm cm')


-- try to reduce the supplied VPreds as far as possible
-- returning the underlying preds required
reducePredsAggressive :: DVS -> [EPred] -> [VPred] -> TI SolveResult
reducePredsAggressive dvs es vps0 = do
  -- traceM ("reducePredsAggressive (enter): " ++ ppReadable vps0)
  (vps1, s1, sbs1) <- joinNeededCtxs vps0
  checkJoinCtxs "reducePredsAggressive 1" vps0 s1 vps1
  reducePredsAggressive' dvs es sbs1 s1 vps1

reducePredsAggressive' :: DVS -> [EPred] -> SolvedBinds -> Subst -> [VPred] ->
                          TI SolveResult
reducePredsAggressive' dvs es sbs1 s1 vps1 = do
  -- Note that we are calling satMany' here, which does not apply the sorting optimization.
  -- There are some existing bugs where the order in which preds are reduced affects whether
  -- instance resolution succeeds (see bsc-contrib/Libraries/GenC/GenCMsg/GenCMsg.bs),
  -- so we conservatively preserve the original order.
  -- Sorting or not sorting here does not seem to have a measurable effect on the overall
  -- performance of type checking.
  (SolveResult vps2 sbs2 s2, _) <- maskAllowIncoherent $ satMany' Committable dvs es [] emptySBs s1 vps1
  checkJoinCtxs "reducePredsAggressive 2" vps1 s2 vps2
  let badCon (TyCon _ _ (TItype _ _)) = True
      badCon (TyCon _ _ (TIatf {})) = True
      badCon (TyCon i _ _) | i == idId = True
      badCon _ = False
      hasBadCon = any (anyOpenTyCon badCon) [ t | IsIn _ ts <- map toPred vps2, t <- ts ]
  if hasBadCon then do
    -- loop to keep synonyms and type functions out of instance heads
    vps2' <- concatMapM (expTConPred . expandSynVPred) vps2
    reducePredsAggressive' dvs es (sbs2 <++ sbs1) s2 vps2'
   else do
    -- satMany is inside a loop, so it doesn't consistently apply
    -- its accumulated substitution to the reduced predicates.
    -- Apply the substitution here to clean that up before returning
    -- to the external caller.
    --
    -- The callers of aggressive reduction (CtxRed signature
    -- simplification, tiImpls' proviso generation, the error
    -- reporters) all need a final residual, so the numeric preds are
    -- decided here.
    let vps2' = apSub s2 vps2
    (vps3, nsbs) <- batchSolveNumericPreds (apSub s2 es) vps2'
    return (SolveResult vps3 (nsbs <++ sbs2 <++ sbs1) s2)

-- note that the subst we return is safe to commit to as long as the
-- instance match isn't incoherent (or if we are ok committing to an
-- incoherent match)
-- A successful predicate reduction: the residual goals (the matched
-- instance's context), the dictionary binding, the fundep improvement
-- to apply, the matched instance head when the match was
-- information-dependent (Nothing for a coherent match), and the
-- defining package.
data Reduction = Reduction {
        redGoals      :: [VPred],
        redBind       :: SolvedBind,
        redSubst      :: Subst,
        redIncoherent :: Maybe Pred,
        redPackage    :: Maybe Id
    }

instance PPrint Reduction where
    pPrint d p (Reduction qs sb us minst mpkg) =
        pPrint d p ((qs, sb, us), (minst, mpkg))

reducePred :: [EPred] -> DVS -> VPred -> TI (Maybe Reduction)
reducePred _eps dvs (VPred w pp@(PredWithPositions pr@(IsIn c ts) pos anc)) = do
    pushSatStackContext
    bound_tyvars <- getBoundTVs
    allow_incoh <- getAllowIncoherent
    ts' <- mapM normT ts
    let pr' = IsIn c ts'
        pp' = PredWithPositions pr' pos anc
        v' = VPred w pp'
        -- Quick pre-check: can the instance head possibly match the predicate?
        -- Compares head type constructors at non-determined fundep positions.
        -- If both sides have a concrete non-synonym constructor and they
        -- differ, no match is possible so we skip the expensive newInst call.
        -- We only check non-fundep positions because fundep-determined
        -- positions are resolved via mgu after the initial match.
        -- matchTop picks the first fundep row that works, so we need ANY
        -- fundep to work.
        canMatch :: Pred -> Pred -> Bool
        canMatch (IsIn c1 pred_ts) (IsIn _ inst_ts) =
            any checkFD $ funDeps c1
          where
            checkFD bs = and
                [ case (leftNonSynTyCon pt, leftNonSynTyCon it) of
                    (Just pc, Just ic) -> pc == ic
                    _ -> True
                | (False, pt, it) <- zip3 bs pred_ts inst_ts ]
            -- Extract head TyCon Id only if it's not a type synonym, ATF,
            -- or primitive type function (those could expand/evaluate to
            -- match anything, so a head mismatch is not a clash)
            leftNonSynTyCon t =
                case leftTyCon t of
                    Just (TyCon _ _ (TItype {})) -> Nothing  -- synonym
                    Just (TyCon _ _ (TIatf {}))  -> Nothing  -- ATF
                    Just (TyCon i _ _)
                        | isPrimTFunName i       -> Nothing  -- TAdd etc.
                        | otherwise              -> Just i
                    _                            -> Nothing

        -- "sel" holds the heads of the earlier instances that the
        -- predicate's inputs may yet select (see inputsMaySelect).
        -- Without a determined position that is the whole-head check
        -- that just failed, so "sel" is tracked only when it can differ.
        track_sel = any or (funDeps c) &&
                    not (outputFallThroughAllowed allow_incoh c)
        f :: Bool -> [Pred] -> [Inst] -> TI (Maybe Reduction)
        f incoherent sel [] = return Nothing
        f incoherent sel (i@(Inst _ _ (_ :=> h_orig) _):is)
          | useLegacyInstIndex && not (canMatch pr' h_orig) = f incoherent sel is
        f incoherent sel (i:is) = do
                (m_tv, i'@(Inst _ _ (_ :=> h) _)) <- newInst i (getVPredPositions v')
                x <- byInst v' i'
                case x of
                   NoMatch -> do
                     let chk = earlierInstanceMayCapture pr' h
                         sel' | track_sel && not chk && inputsMaySelect pr' h = h : sel
                              | otherwise = sel
                     f (chk || incoherent) sel' is
                   Defer ->
                     -- a rigid deferral: the row's determined positions
                     -- unify unguarded, so the whole head does -- this
                     -- instance may capture the predicate after
                     -- refinement, which is exactly what the
                     -- accumulator tracks
                     f True sel is
                   Conflict -> do
                     ai <- getAllowIncoherent
                     if outputFallThroughAllowed ai c
                       then
                         -- Legacy/relational policy: skip the instance,
                         -- allowing a later (less specific) one to be
                         -- selected by its outputs.  An `incoherent' class
                         -- has declared that its resolution is not a
                         -- function of its inputs (e.g. the Has_tpl_n
                         -- tuple machinery), so the ordered-clause
                         -- discipline does not apply to it.  An
                         -- output-conflict skip is the definition of
                         -- output-driven selection -- the demanded
                         -- output just chose against this clause -- so
                         -- the eventual match past it is
                         -- information-dependent and MUST carry the
                         -- flag: an unmarked match would be treated as
                         -- coherent evidence (unique, so eligible for
                         -- reuse that would freeze one context's
                         -- relational choice into another's).  Under
                         -- the -legacy-defer-instances flag the match
                         -- stays unmarked, as it was before.
                         f (incoherent || not legacyDeferInstances) sel is
                       else
                         -- Ordered-clause fundep semantics: this instance's
                         -- input positions match, so it is the selected
                         -- clause, and inputs only become more concrete
                         -- under refinement, so no other clause can ever be
                         -- selected.  Its determined positions cannot unify
                         -- with the predicate's, so the predicate is
                         -- unsatisfiable as stated: falling through to a
                         -- later clause would let the demanded output
                         -- choose the clause, violating the functional
                         -- dependency.  Stop the walk and leave the
                         -- predicate unreduced; the standard
                         -- unresolved-context reporting applies.
                         return Nothing
                   Match (InstMatch qs sb inst_subst fd_subst mpkg) -> do
                     -- when ((not $ null qs) && (not $ isNullSubst inst_subst)) $
                     --     traceM("qs, inst_subst, fd_subst: " ++ ppReadable (qs, inst_subst, fd_subst))
                     -- does the inst_subst affect anything *outside* of the instance?
                     let bad_inst_subst = fromMaybe inst_subst $
                                          fmap (flip trimSubst $ inst_subst) m_tv
                     when (not (isNullSubst bad_inst_subst)) $
                       internalError("reducePred - bad inst subst: " ++
                                     ppReadable (v', i', m_tv, inst_subst, fd_subst, incoherent))
                     let Inst _ _ (_ :=> h) _ = i
                     -- An earlier instance that the inputs may still
                     -- select (once this match's improvement is applied)
                     -- makes this match depend on what is known so far,
                     -- like one that an earlier instance unifies with.
                     let incoherent' = incoherent ||
                                       any (inputsMaySelect (apSub fd_subst pr')) sel
                     let minst = toMaybe incoherent' h
                         -- Mark the binding incoherent, so that warnTransitiveIncoherent
                         -- can identify bindings that transitively depend on it.
                         sb'   = if incoherent' then markIncoherent sb else sb
                         -- Record the class so warnTransitiveIncoherent can check allowIncoherent.
                         sb''  = sb' { solvedClass = Just c }
                     return $ Just (Reduction qs sb'' fd_subst minst mpkg)

    let is' = genInsts c bound_tyvars dvs pr'
    r <- f False [] is'
    rpTrace ("reducePred " ++ ppReadable (dvs, pr', is', r)) $ return ()
    popSatStackContext
    -- Numeric predicates that instance reduction cannot discharge are
    -- no longer sent to the proviso SAT solver here, one at a time
    -- with a fresh solver per query; they flow to the end of the
    -- enclosing satisfy loop, where batchSolveNumericPreds proves the
    -- whole residual set in one solver session (see there).
    return r

predMayUnify :: Maybe Int -> [TyVar] -> Pred -> Pred -> Bool
predMayUnify mMark bound_tyvars (IsIn c1 ts1) (IsIn c2 ts2)
    | c1 == c2 && tyConOf c1 == tyConOf c2 = mayUnifyScoped mMark bound_tyvars ts1 ts2
    | otherwise = False

-- Check shared by the walk (reducePred) and the reducibility
-- probe (isReduciblePred): could this earlier instance still capture
-- the predicate under SOME refinement?  Refinement includes call-site
-- instantiation of the definition's rigid variables, so the check
-- must not treat the bound set as fixed (it unifies with an empty
-- bound set): otherwise a rigid-headed predicate would prune every
-- specific instance here and a catch-all below would look
-- uniquely-matching (coherent) inside the definition while call
-- sites would select the specific instance -- exactly the
-- incoherence this check exists to detect.
earlierInstanceMayCapture :: Pred -> Pred -> Bool
earlierInstanceMayCapture (IsIn c1 ts1) (IsIn c2 ts2)
    | c1 == c2 && tyConOf c1 == tyConOf c2 = isJust (mguModal [] ts1 ts2)
    | otherwise = False

-- Could the predicate's inputs still select this instance under some
-- refinement?  Under ordered-clause semantics an instance is selected
-- by the input positions of a fundep row alone, so only those are
-- compared: an instance whose inputs come to match is the selected
-- clause even when its determined positions clash with the predicate
-- (that is a fundep conflict, not a reason to prefer a later instance).
inputsMaySelect :: Pred -> Pred -> Bool
inputsMaySelect (IsIn c1 ts1) (IsIn c2 ts2)
    | c1 /= c2 || tyConOf c1 /= tyConOf c2 = False
    | otherwise = any inputs_unify (funDeps c1)
  where inputs_unify bs =
            let nbs = map not bs
            in  isJust (mguModal [] (boolCompress nbs ts1) (boolCompress nbs ts2))

-- What allows output-driven fall-through: the class's own
-- `incoherent' annotation, with
-- the global -legacy-defer-instances flag or the hidden
-- -incoherent-instance-matches default (the "ai" argument) as
-- fallbacks.  This is THE single statement of the exemption; the
-- walk, the reporting probe, and the reducibility probe all consult
-- it.
outputFallThroughAllowed :: Bool -> Class -> Bool
outputFallThroughAllowed ai c =
    legacyDeferInstances || fromMaybe ai (allowIncoherent c)

-- True iff the class declares at least one functional dependency with a
-- determined output position (excluding MakeSymTab's dummy all-False row).
hasRealFunDeps :: Class -> Bool
hasRealFunDeps c = any or (funDeps c)

-- Functional-dependency rows that unconditionally guarantee output uniqueness
-- in the active resolution mode: excludes incoherent/fall-through classes,
-- inverse built-in numeric rows that are non-injective (such as Mul at 0),
-- and classes with instances whose output variables are uncovered (T0160).
-- Precomputed lazily per Class in Pred.computeSoundFDRows.
soundFDRows :: Bool -> Class -> [[Bool]]
soundFDRows ai c
    | outputFallThroughAllowed ai c = []
    | ai        = cs_sound_fds_incoh c
    | otherwise = cs_sound_fds_strict c

-- Functional-dependency rows of closed-world built-in numeric preclasses:
-- only these rows justify pairwise output equality on abstract inputs without
-- a matching instance, because user-defined classes are open-world across
-- packages and allow disjoint uncovered instances (warning T0160).
soundPreClassFDRows :: Bool -> Class -> [[Bool]]
soundPreClassFDRows ai c
    | isPreClass c = soundFDRows ai c
    | otherwise    = []

isSoundATF :: Bool -> Class -> [Int] -> Int -> Bool
isSoundATF ai c paramIdxs targetIdx =
    let paramSet = S.fromList paramIdxs
        rowCovers bs =
            let inpIdxs = [ i | (i, d) <- zip [0..] bs, not d ]
                outIdxs = [ i | (i, d) <- zip [0..] bs, d ]
            in  targetIdx `elem` outIdxs && all (`S.member` paramSet) inpIdxs
    in  any rowCovers (soundFDRows ai c)

-- One fundep row of an instance-head comparison: non-fundep positions
-- via the caller's match function, then the determined positions via
-- unification.  This is the single statement of the row core;
-- matchTop and matchTopIsReducible both consume it.
-- The three-way result of matching a predicate against an instance
-- head (or one fundep row of it).  The reducibility probes reuse the
-- shape with a = () and a weaker reading: there NoMatch means "no
-- conclusion from this instance".
data Match a =
      NoMatch    -- the input (non-determined) positions do not match
    | Defer      -- the inputs match and the determined positions fail
                 -- to unify only because of the bound-variable guard:
                 -- the improvement would have to substitute a rigid
                 -- variable, which must become an equality constraint,
                 -- never a substitution.  Neither a match nor a
                 -- conflict yet -- retry when the predicate is more
                 -- refined
    | Conflict   -- the inputs match but the fundep-determined
                 -- positions clash: under ordered-clause fundep
                 -- semantics this instance is the selected clause and
                 -- the predicate is unsatisfiable as stated
    | Match a    -- the head matches, carrying evidence

-- The first Match wins; otherwise any Conflict decides (a conflict in
-- one row's determined positions blocks a one-way match of those
-- positions in the mirror row, preserving the legacy row fall-back
-- for multi-fundep classes); otherwise any Defer survives (a rigid
-- improvement is pending); otherwise NoMatch.
firstMatch :: [Match a] -> Match a
firstMatch ms = case [ m | m@(Match _) <- ms ] of
                  (m:_) -> m
                  [] | any isConflict ms -> Conflict
                     | any isDefer ms    -> Defer
                     | otherwise         -> NoMatch
  where isConflict Conflict = True
        isConflict _        = False
        isDefer Defer = True
        isDefer _     = False

-- Compare one fundep row of a predicate against an instance head:
-- the row's input positions must match, per the caller's match
-- function, and the determined positions must then unify.  On Match,
-- the evidence is the input-match substitution (which specializes
-- the instance) paired with the fundep improvement (to apply to the
-- monad) and any numeric equalities it requires.
matchFDRow :: Maybe Int -> [TyVar] -> ([Type] -> [Type] -> Maybe Subst)
           -> [Type] -> [Type] -> [Bool]
           -> Match (Subst, (Subst, [(Type, Type)]))
matchFDRow mMark bound_tyvars mtch ts1 ts2 bs =
    let nbs = map not bs
        v1 = boolCompress nbs ts1
        v2 = boolCompress nbs ts2
    in  case mtch v1 v2 of
          Nothing -> NoMatch
          Just ms ->
              let fd1 = apSub ms (boolCompress bs ts1)
                  fd2 = apSub ms (boolCompress bs ts2)
              in  case mguScoped mMark bound_tyvars fd1 fd2 of
                    Just us -> Match (ms, us)
                    Nothing ->
                        -- Distinguish a genuine structural clash in the
                        -- determined positions (final, under
                        -- ordered-clause fundep semantics) from a
                        -- failure induced only by the bound-variable or
                        -- untouchable-variable guard: if the unguarded
                        -- unifier succeeds, defer rather than commit a
                        -- false conflict.
                        case mguModal [] fd1 fd2 of
                          Nothing -> Conflict
                          Just _  -> Defer

-- Probe for error reporting: is this predicate unsatisfiable as stated
-- because of an ordered-clause fundep conflict?  Under ordered-clause
-- semantics the instances of a coherent class are clauses selected by
-- the fundep input positions; when the predicate's inputs select an
-- instance whose determined positions cannot unify with the
-- predicate's, reducePred stops the walk and the predicate surfaces as
-- an unresolved context.  This re-runs the walk at reporting time
-- (when the predicate is maximally refined) to recover the selected
-- instance for a dedicated error message.  Returns the normalized
-- predicate and the instantiated head of the conflicting instance.
findFunDepConflict :: VPred -> TI (Maybe (Pred, Pred))
findFunDepConflict (VPred _ (PredWithPositions (IsIn c ts) pos _)) = do
    ai <- getAllowIncoherent
    if isPreClass c || name c == CTypeclass idTypeEq || outputFallThroughAllowed ai c
      then return Nothing
      else do
        bound_tyvars <- getBoundTVs
        mMark <- getEqMark
        ts' <- mapM normT ts
        let pr' = IsIn c ts'
            -- probe with matchTop directly: this runs on the error
            -- path only, and byInst's extra work (minting subgoal
            -- dictionaries and bindings) is a pure relabeling of
            -- matchTop's verdict that would be discarded here
            walk [] = return Nothing
            walk (i:is) = do
                (_, Inst _ _ (_ :=> h) _) <- newInst i pos
                case matchTop mMark bound_tyvars matchList h pr' of
                  -- an earlier instance that the inputs may yet
                  -- select leaves the selection open: no conflict
                  NoMatch | inputsMaySelect pr' h -> return Nothing
                          | otherwise             -> walk is
                  -- the inputs select this instance, and its determined
                  -- types differ from the predicate's at a rigid or
                  -- untouchable variable: report this instance, never a
                  -- later one (instances are tried in order)
                  Defer     -> return (Just (pr', h))
                  Conflict  -> return (Just (pr', h))
                  Match _   -> return Nothing
        walk (genInsts c bound_tyvars Nothing pr')

dvsSub :: Subst -> DVS -> DVS
dvsSub s dvs = dvs
{-
dvsSub _ Nothing = Nothing
dvsSub s dvs =
    if isNullSubst s then
        dvs
    else
        traces ("dvsSub " ++ ppReadable (dvs, s)) dvs
-}

-- A successful instance match: the instance's context as new goals,
-- the dictionary binding, the specializing and fundep-improvement
-- substitutions, and the defining package (for import tracking).
data InstMatch = InstMatch {
        imGoals     :: [VPred],
        imBind      :: SolvedBind,
        imInstSubst :: Subst,
        imFdSubst   :: Subst,
        imPackage   :: Maybe Id
    }

byInst :: VPred -> Inst -> TI (Match InstMatch)
byInst (VPred i p) (Inst e _ (ps :=> h) pkg) = do
    -- no longer necessary because reducePred now provides a fresh instance
    -- Inst e _ (ps :=> h) <- newInst ii (getPredPositions p)
    bound_tyvars <- getBoundTVs
    mMark <- getEqMark
    let m = matchTop mMark bound_tyvars matchList
                     h (removePredPositions p)
    -- rtrace ("byInst " ++ ppReadable (p, ps :=> h, m)) $ return ()
    case m of
     NoMatch -> return NoMatch
     Defer -> return Defer
     Conflict -> return Conflict
     Match (inst_subst, (fd_subst, num_eqs)) -> do
        let s = fd_subst @@ inst_subst
        vs <- mapM (const newDict) ps
        -- if the instance is recursive (has a proviso for itself and expects
        -- a dictionary argument for that), then don't use a new dictionary
        -- for that argument, just pass the instance to itself
        let isSelfRec = any (== p) (apSub s ps)
            vs' = zipWith (\ x y -> if (y == p) then i else x) vs (apSub s ps)
        eq_ps <- mapM (eqToPred (getPredPositions p)) num_eqs
        let eq_pwps = map (mkPredWithPositions []) eq_ps
        eq_vs <- mapM (const newDict) eq_pwps
        -- if p introduces a new predicate, carry on the position info,
        -- and record p (and its own reduction chain) as the ancestry of
        -- the residual, for error reporting in terms of the user-written
        -- root predicate
        let p_ancestors = mkPredAncestor p : getPredAncestors p
            mkvpred x y = VPred x (addPredAncestors
                                       (addPredPositions y (getPredPositions p))
                                       p_ancestors)
            -- if the instance is recursive one of these will be unused?
            ps' = zipWith mkvpred (vs ++ eq_vs) (map (apSub s) (ps ++ eq_pwps))
            t = predToType (apSub s h)
            e' = apSub s e
        ps'' <- concatMapM (expTConPred . expandSynVPred) ps'
        -- rtrace ("byInst: " ++ ppReadable (ps', e', t)) $ return ()
        let binding = (i, t, CApply e' (map CVar vs'))
            -- The binding's expression does not reference the deferred
            -- numeric-equality dictionaries (eq_vs), but it is only
            -- valid evidence if those equalities hold; record them as
            -- semantic dependencies so anything walking a binding's
            -- free variables (emission ordering, later reuse checks)
            -- sees the obligation (see SolvedBinds.addBindDeps).
            solvedBind = addBindDeps eq_vs (mkSolvedBind binding isSelfRec)
        return (Match (InstMatch ps'' solvedBind inst_subst fd_subst pkg))

-- Create a new instance by replacing the type variables in the instance
-- with fresh variables.
-- Give the variables a position based on where the predicate was
-- introduced (the list of positions is the positions where the predicate
-- was introduced). XXX unfortunately we can only pass one pos to the var
-- Also the lowest TVar, for use in trimming
newInst :: Inst -> [Position] -> TI (Maybe TyVar, Inst)
newInst ii@(Inst _ vs _ _) poss = do
    let getpos v = getMostUsefulPosition poss (getPosition v)
    when doVarTrace $ traceM ("newInst " ++ ppReadable ii)
    ts <- mapM (\ v -> newTVar "newInst" (kind v) (getpos v)) vs
    let v = case ts of
                (TVar x:xs) -> Just x
                _ -> Nothing
    return (v, apSub (mkSubst (zip vs ts)) ii)

lookfor :: Maybe Int -> [TyVar] -> VPred -> [EPred] -> Maybe (Bind, (Subst, [(Type, Type)]))
lookfor _ _ _ [] = Nothing
lookfor mMark bound_tyvars v@(VPred i pp) eps@(EPred e pr':ps) =
    let pr = removePredPositions pp
        meq x y = if x == y then Just nullSubst else Nothing
    in  -- traces ("lookfor " ++ ppReadable (pr, pr', ps)) $
        -- A given is not an instance clause, so Conflict here just means
        -- this given does not discharge the predicate; keep looking.
        case matchTop mMark bound_tyvars meq pr pr' of
        Match (inst_subst, fd_subst_and_eqs) | isNullSubst inst_subst ->
            Just ((i, predToType pr, e), fd_subst_and_eqs)
        Match (inst_subst, fd_subst) ->
            internalError ("lookfor bad: " ++
                           ppReadable (bound_tyvars, v, eps, inst_subst, fd_subst))
        _ -> lookfor mMark bound_tyvars v ps

commute :: [Type] -> [Type]
commute ts@[t1,t2] = [t2, t1]
commute ts@[t1,t2,t3] = [t2, t1, t3]
commute _ = internalError("commutative class not taking two or three arguments")

bySuperE :: EPred -> [EPred]
bySuperE ep@(EPred e p@(IsIn c ts)) = ep : eps ++ comm
  where s       = mkSubst (zip (csig c) ts)
        esupers = map (\ (CTypeclass i, p) ->
                        let p' = apSub s p
                        in  EPred (CApply (cTApply (CSelectT (typeclassId $ name c) i) ts) [e]) p') (super c)
        eps     = concatMap bySuperE esupers
        comm    = if (isComm c) then {- (traces ("expr: " ++ ppReadable e) $-}
                     [(EPred e (IsIn c (commute ts)))]
                  else []

-- Match a predicate against an instance head: each fundep row goes
-- through matchFDRow and the rows join with firstMatch.  The "match"
-- function decides how non-fundep positions compare: byInst passes
-- one-way list matching; lookfor passes equality.
-- XXX the fundep lists are not used jointly?
matchTop :: Maybe Int -> [TyVar] ->
            ([Type] -> [Type] -> Maybe Subst) ->
            Pred -> Pred -> Match (Subst, (Subst, [(Type, Type)]))
matchTop mMark bound_tyvars mtch (IsIn c1 ts1) (IsIn c2 ts2)
    | c1 /= c2 || tyConOf c1 /= tyConOf c2 = NoMatch
    | otherwise = firstMatch [ matchFDRow mMark bound_tyvars mtch ts1 ts2 bs
                             | bs <- funDeps c1 ]


-------

findAssump :: Id -> [Assump] -> TI Assump
findAssump i as =
    case [ sc | (i':>:sc) <- as, i==i' ] of
    [] -> do
        s <- getSymTab
        case findVar s i of
         Nothing -> errorAtId EUnboundVar i
         Just (VarInfo _ a d pkg) -> do
            recordPackageUse pkg
            case d of
                Nothing -> return ()
                Just str -> twarn (getPosition i,
                                   WDeprecated "definition" (pfpString i) str)
            return (updAssumpPos i a)
    sc : _ -> return (i :>: sc)

-------


convCQTypePreservingGenMVs :: CQType -> TI (Qual Type)
convCQTypePreservingGenMVs cqt = do
    symt <- getSymTab
    bvs <- getBoundTVs
    sCur <- getSubst
    let bvIdSet = S.fromList (map getTyVarId bvs)
        genMVMap = foldl' (\mp mv@(TyVar u num _) ->
                             if num /= noTyVarNo && num /= boundTyVarNo && not (S.member u bvIdSet)
                             then M.insertWith (\_ old -> old) u mv mp
                             else mp)
                          M.empty (tv cqt)
        genAssumps = [ (u, kind mv) | (u, mv) <- M.toList genMVMap ]
    qt0 <- case convCQTypeWithAssumps symt genAssumps cqt of
             Left emsg -> err emsg
             Right qt  -> return qt
    if M.null genMVMap
      then return qt0
      else
        let genPairs =
              [ (v, apSub sCur (TVar mv))
              | v@(TyVar u _ _) <- tv qt0
              , not (S.member u bvIdSet)
              , Just mv <- [M.lookup u genMVMap] ]
        in  return (apSub (mkSubst genPairs) qt0)

mkSchemeNoBVs :: CQType -> TI Scheme
mkSchemeNoBVs cqt = do
    bvs <- getBoundTVs
    qt <- convCQTypePreservingGenMVs cqt
    let genVars = [ v | v <- tv qt \\ bvs, not (isGeneratedTVar v) ]
    return (quantify genVars qt)

mkQualType :: CQType -> TI (Qual Type)
mkQualType = convCQTypePreservingGenMVs

convTyAppArgs :: [Kind] -> [CType] -> TI ([VPred], [Type])
convTyAppArgs _ [] = return ([], [])
convTyAppArgs expectedKs cTys = do
    symt <- getSymTab
    bvs <- getBoundTVs
    let bvMap = foldl' (\mp bv -> M.insertWith (\_ inner -> inner) (getTyVarId bv) bv mp)
                       M.empty bvs
        bvAssumps = [ (i, kind bv) | (i, bv) <- M.toList bvMap ]
    pairs <- zipWithM (convOne symt bvMap bvAssumps) expectedKs cTys
    let (pss, tys) = unzip pairs
    return (concat pss, tys)
  where
    replaceWilds :: Int -> [Id] -> CType -> (Int, [Id], CType)
    replaceWilds !n revWs (TVar (TyVar u _ _))
        | getIdFString u == fsUnderscore =
            let wId = mkId (getIdPosition u) (mkFString ("_tyw#" ++ show n))
                !n' = n + 1
            in  (n', wId : revWs, cTVar wId)
    replaceWilds !n revWs (TAp f a) =
        let (n1, revWs1, f') = replaceWilds n revWs f
            (n2, revWs2, a') = replaceWilds n1 revWs1 a
        in  (n2, revWs2, TAp f' a')
    replaceWilds !n revWs (TForall fvs (CQType ps body)) =
        let stepPred (nAcc, wsAcc, revPs) (CPred cls ts) =
                let (nAcc', wsAcc', revTs) =
                        foldl' (\(nc, wc, rts) t ->
                                  let (nc', wc', t') = replaceWilds nc wc t
                                  in  (nc', wc', t' : rts))
                               (nAcc, wsAcc, []) ts
                in  (nAcc', wsAcc', CPred cls (reverse revTs) : revPs)
            (n1, revWs1, revPs') = foldl' stepPred (n, revWs, []) ps
            (n2, revWs2, body')  = replaceWilds n1 revWs1 body
        in  (n2, revWs2, TForall fvs (CQType (reverse revPs') body'))
    replaceWilds !n revWs t = (n, revWs, t)

    convOne symt bvMap bvAssumps ek ct0 = do
        case firstDefMonadPos ct0 of
          Just dmPos -> err (dmPos, ESyntax (quote "module") ["type"])
          Nothing    -> return ()
        let (_, revWIds, ct1) = replaceWilds 0 [] ct0
            wIds = reverse revWIds
            wIdSet = S.fromList wIds
            genMVMap = foldl' (\mp mv@(TyVar u num _) ->
                                 if num /= noTyVarNo && num /= boundTyVarNo && not (M.member u bvMap)
                                 then M.insertWith (\_ old -> old) u mv mp
                                 else mp)
                              M.empty (tv ct1)
            genAssumps = [ (u, kind mv) | (u, mv) <- M.toList genMVMap ]
        t0 <- case convCTypeWithKind symt (bvAssumps ++ genAssumps) wIds ek ct1 of
                Left emsg -> err emsg
                Right ty  -> return ty
        let wildTyVars =
              [ v | v@(TyVar u _ _) <- tv t0, S.member u wIdSet ]
        wPairs <- mapM (\wv@(TyVar u _ wk) -> do
                          mv <- newTVar "CTyApp _" wk u
                          return (wv, mv))
                       wildTyVars
        sCur <- getSubst
        let bvPairs =
              [ (v, TVar bv)
              | v@(TyVar u _ _) <- tv t0
              , not (S.member u wIdSet)
              , Just bv <- [M.lookup u bvMap] ]
            genPairs =
              [ (v, apSub sCur (TVar mv))
              | v@(TyVar u _ _) <- tv t0
              , not (S.member u wIdSet)
              , not (M.member u bvMap)
              , Just mv <- [M.lookup u genMVMap] ]
            t1 = apSub (mkSubst (wPairs ++ bvPairs ++ genPairs)) t0
        expTFun (expandSyn t1)

-------

rmPatLit :: CPat -> TI (CPat, [CQual])
--rmPatLit p = return (p, [])
rmPatLit (CPCon i ps) = do
    pqs <- mapM rmPatLit ps
    let (ps', qss) = unzip pqs
    return (CPCon i ps', concat qss)
rmPatLit (CPstruct mb i ips) = do
    let f (i, p) = do (p, qs) <- rmPatLit p; return ((i, p), qs)
    ipqs <- mapM f ips
    let (ips', qss) = unzip ipqs
    return (CPstruct mb i ips', concat qss)
rmPatLit p@(CPVar _) = return (p, [])
rmPatLit (CPAs i p) = do
    (p', qs) <- rmPatLit p
    return (CPAs i p', qs)
rmPatLit p@(CPAny {}) = return (p, [])
rmPatLit (CPLit (CLiteral p l)) = do
    v <- newVar p "rmPatLit"
    return (CPVar v, [CQFilter (cVApply idEqual [CVar v, CLit (CLiteral p l)])])
rmPatLit (CPMixedLit pos base ps) = do
    -- only binary, hex and octal are legal
    let bitwidth = log2 base
    v <- newVar pos "rmPatLit"
    let mkLit len val = CLit (CLiteral pos (LInt (IntLit { ilWidth = Just len,
                                                           ilBase = base,
                                                           ilValue = val })))
        mkUnsizedLit val = CLit (CLiteral pos (LInt (ilDec val)))
    let foldfunc (len, Nothing)  (idx, quals) = (idx + (len * bitwidth), quals)
        foldfunc (len, Just val) (idx, quals) =
            let bitsize = len * bitwidth
                lo = mkUnsizedLit idx
                hi = mkUnsizedLit (idx + bitsize - 1)
                extract_expr = CSub2 (CVar v) hi lo
                val_expr = mkLit bitsize val
                q = CQFilter (cVApply idEqual [extract_expr, val_expr])
            in  (idx + bitsize, q:quals)
        (_, quals) = foldr foldfunc (0,[]) ps
    return (CPVar v, quals)
rmPatLit (CPCon1 ti i p) = do
    (p', qs) <- rmPatLit p
    return (CPCon1 ti i p', qs)
rmPatLit (CPConTs ti i ts ps) = do
    pqs <- mapM rmPatLit ps
    let (ps', qss) = unzip pqs
    return (CPConTs ti i ts ps', concat qss)
rmPatLit _ = internalError "TCMisc.rmPatLit"

rmQualLit :: CQual -> TI [CQual]
rmQualLit q@(CQFilter _) = return [q]
rmQualLit (CQGen i p e) = do
    (p', qs) <- rmPatLit p
    return (CQGen i p' e : qs)

-------

-- only for expanding synonyms when you are NOT on a type-checking monad
-- will substitute in fresh variables for all type variables in the input type
-- to avoid variable capture
expandSynN :: Flags -> SymTab -> Type -> Type
expandSynN flags s t =
   -- should only need to match instances for coherent typeclasses
   -- XXX user code corner-case?
   case tiResult $ runTI flags False s $
                do addBoundTVs (tv t) -- to prevent generated variable capture
                   normT t
   of  Left msg -> internalError ("expandSynN " ++ ppReadable msg)
       Right t  -> t

normT :: Type -> TI Type
normT t = do
    s0 <- getSubst
    es <- getEqSubst
    let t' = expandSyn (apEqSub es (apSub s0 t))
    (ps, t'') <- expTFun t'
    -- traceM ("normT: " ++ ppReadable (t,t',(ps,t'')))
    if null ps then
        return t''
     else do
        -- A type function can expand to a pred that is satisfied locally by an explicit pred.
        eps <- getAllSolvingExplPreds
        (ps', _) <- satisfy eps ps
        --unless (null ps') (internalError ("expandSynN " ++ ppReadable (t, ps')))
        if not (null ps') then
            return t'                -- XXX could expand some
         else do
            s <- getSubst
            let t''' = expandSyn (apEqSub es (apSub s t''))
            --traces ("normT " ++ ppReadable (ps', t''', s)) $ return ()
            return t'''

-- expands synonyms and applies the substitution
-- to get a "fully desugared" type based on all
-- available information
expandFullType :: Type -> TI (Type)
expandFullType t = do
                      s <- getSubst
                      es <- getEqSubst
                      tunexp <- normT t
                      let t' = expandSyn (apEqSub es (apSub s tunexp))
                      return (t')

-- True when v occurs strictly inside t0 along a path of non-empty
-- generative-injective TyCon applications (e.g. a in Maybe a or a -> b),
-- establishing that TypeEq (TVar v) t0 is uninhabited.
occursUnderInjective :: TyVar -> Type -> Bool
occursUnderInjective v t0 =
    case splitTAp t0 of
      (TCon tc, args@(_:_)) | isInjectiveTyCon tc ->
          any (occursInArg v) args
      _ -> False
  where
    occursInArg u (TVar u') = u == u'
    occursInArg u t = occursUnderInjective u t

-- Probe whether a normalized non-TypeEq given predicate uniquely selects a
-- covered coherent instance (with no earlier unifiable instance and all
-- instance premises discharged) and return the resulting output equalities.
-- Shared by TCheck (enterEqScope), IConv, and ISyntaxCheck so all three
-- phases use identical ordered lookup, premise solving, and overlap checks.
probeCoherentGivenImprovement
    :: Position -> Bool -> [TyVar] -> S.Set TyVar
    -> [EPred] -> EqCanon -> [EPred] -> Maybe Int -> Pred
    -> TI [(Type, Type)]
probeCoherentGivenImprovement pos ai allBound allBoundSet allExpl curCanon curDer mMark pGiven@(IsIn c ts)
    | isPreClass c = return []
    | let rows = soundFDRows ai c, null rows = return []
    | otherwise = do
        let rows = soundFDRows ai c
            walk _ [] = return []
            walk earlierMay (inst0 : restInsts)
                | earlierMay = return []
                | otherwise = do
                    mProbe <- runSpeculativeTI $ do
                        (_, Inst _ _ (inst_qs :=> inst_h@(IsIn _ inst_ts)) _) <- newInst inst0 [pos]
                        -- A downstream client package can introduce a more specific
                        -- overlapping instance with a different FD output whenever the
                        -- selected instance's FD-determining inputs still contain type
                        -- variables (such as `instance Rel (Maybe Bool) Integer`
                        -- specializing `instance Rel (Maybe t) Bool`), or whenever a
                        -- non-preclass premise computes an output variable.  Only fire
                        -- when the selected instance's FD-determining inputs (and the
                        -- given's inputs) are ground, or for primitive `Bits (Bit n) n`
                        -- (whose representation is fixed by Prelude and cannot be
                        -- validly overridden by a narrower `Bits (Bit k) m` instance
                        -- without changing Bit k's hardware width), and when the
                        -- output is ground after matching or depends only on closed
                        -- built-in preclasses.
                        let hasTFunCon (TyCon _ _ (TIatf {})) = True
                            hasTFunCon (TyCon i _ _)          = isPrimTFunName i || i == idId
                            hasTFunCon _                      = False
                            isGroundTypes tys =
                                let tys' = map expandSyn tys
                                in  null (tv tys') && not (any (any hasTFunCon . allTyCons) tys')
                            isBitPrimHead [tArg, TVar vSz]
                                | TAp (TCon (TyCon bc _ _)) (TVar vN) <- expandSyn tArg =
                                    bc == idBit && vN == vSz && null inst_qs
                            isBitPrimHead _ = False
                            isPreClassPWP pwp =
                                let IsIn pcl _ = removePredPositions pwp
                                in  isPreClass pcl
                            isSealedRow bs ms =
                                let gInps = boolCompress (map not bs) ts
                                    iInps = boolCompress (map not bs) inst_ts
                                    iOuts = boolCompress bs (apSub ms inst_ts)
                                    inpsSealed =
                                        (name c == CTypeclass idBits && isBitPrimHead inst_ts && isGroundTypes gInps)
                                        || (isGroundTypes iInps && isGroundTypes gInps)
                                    outsSealed = isGroundTypes iOuts || all isPreClassPWP inst_qs
                                in  inpsSealed && outsSealed
                            matchedRows =
                              [ (ms, bs)
                              | bs <- rows
                              , Just ms <- [matchList (boolCompress (map not bs) inst_ts)
                                                      (boolCompress (map not bs) ts)]
                              , isSealedRow bs ms ]
                        case matchedRows of
                          ((ms, bs) : _) -> do
                            (ctxOk, s_ctx) <-
                              if null inst_qs
                              then return (True, nullSubst)
                              else do
                                setTopEqScope (EqScope curCanon curDer mMark True)
                                vq_list <- concatMapM mkVPredNoNewPos (apSub ms inst_qs)
                                (unsat, _) <- maskAllowIncoherent $
                                                satisfy (apEqSub curCanon (allExpl ++ curDer)) vq_list
                                s_after <- getSubst
                                return (null unsat, s_after)
                            if not ctxOk
                              then return (Right Nothing)
                              else do
                                setTopEqScope (EqScope curCanon curDer mMark True)
                                outInstNorm <- mapM normT
                                                 (map (apEqSub curCanon . apSub s_ctx . apSub ms)
                                                      (boolCompress bs inst_ts))
                                let outFinal = map (apEqSub curCanon) outInstNorm
                                    givenOuts = boolCompress bs ts
                                    onlyScopeVars = all (`S.member` allBoundSet) (tv outFinal)
                                if onlyScopeVars
                                  then return (Right (Just (zip outFinal givenOuts)))
                                  else return (Right Nothing)
                          [] ->
                            return (Left (earlierInstanceMayCapture pGiven inst_h))
                    case mProbe of
                      Just (Right (Just outPairs)) -> return outPairs
                      Just (Right Nothing)         -> return []
                      Just (Left mayCap)           -> walk (earlierMay || mayCap) restInsts
                      Nothing                      -> return []
        walk False (genInsts c allBound Nothing pGiven)

-- Saturate local TypeEq assumptions (and any enclosing TypeEq assumptions
-- unlocked by new associated-type givens) to an idempotent rigid substitution
-- plus derived numeric equalities, setting the untouchability boundary when
-- local equality or refinement assumptions on outer variables are present.
enterEqScope :: Position -> TI ()
enterEqScope pos = do
    topEps <- getTopExplPreds
    topBound <- getTopBoundTVs
    parentScope <- getParentEqScope
    ai <- getAllowIncoherent
    let topBoundSet = S.fromList topBound
        topSuperEps = concatMap bySuperE topEps
        hasExplicitEq =
            any (\(EPred _ (IsIn c _)) ->
                   name c == CTypeclass idTypeEq || name c == CTypeclass idNumEq)
                topSuperEps
        refEps =
            [ p
            | EPred _ p@(IsIn c _) <- topSuperEps
            , name c /= CTypeclass idTypeEq
            , name c /= CTypeclass idNumEq
            , isPreClass c || hasRealFunDeps c ]
        hasGroundSoundFD (IsIn c ts) =
            not (isPreClass c) &&
            any (\bs -> null (tv (map expandSyn (boolCompress (map not bs) ts))))
                (soundFDRows ai c)
        predCountMap =
            foldl' (\mp p ->
                      foldl' (\m v -> if S.member v topBoundSet
                                      then M.insertWith (+) v (1 :: Int) m
                                      else m)
                             mp (tv p))
                   M.empty refEps
        tvOccInType :: TyVar -> Type -> Int
        tvOccInType v (TVar u) = if u == v then 1 else 0
        tvOccInType v (TAp f a) = tvOccInType v f + tvOccInType v a
        tvOccInType v (TForall bvs (CQType ps b))
            | v `elem` bvs = 0
            | otherwise =
                sum [ sum (map (tvOccInType v) pts) | CPred _ pts <- ps ] + tvOccInType v b
        tvOccInType _ _ = 0
        allPurelyInner =
            all (\p -> let vs = tv p
                       in  not (null vs) && all (`S.member` topBoundSet) vs)
                refEps
        isDefinitionalLocalPred (IsIn c ts) =
            let rowDefines bs =
                    or bs &&
                    let outs = boolCompress bs ts
                        outVars = [ v | TVar v <- outs ]
                    in  not (null outs) &&
                        length outVars == length outs &&
                        length (S.fromList outVars) == length outVars &&
                        all (\v -> S.member v topBoundSet &&
                                   M.findWithDefault 0 v predCountMap == 1 &&
                                   sum (map (tvOccInType v) ts) == 1)
                            outVars
            in  any rowDefines (funDeps c)
        hasRefiningFD =
            any hasGroundSoundFD refEps ||
            (not (null refEps) &&
             not allPurelyInner &&
             any (not . isDefinitionalLocalPred) refEps)
        hasTopRefinement = hasExplicitEq || hasRefiningFD
    if null topEps || (not hasTopRefinement && not (es_has_local parentScope))
      then return ()
      else do
        mark0 <- peekTyVarNum
        (norm_trim, _) <- newTVarId "enterEqScope" KStar pos
        allBound <- getBoundTVs
        allExpl <- getExplPreds
        clsNum <- numEqCls
        let allBoundSet = S.fromList allBound
            allSuperExpl = concatMap bySuperE allExpl
            parentCanon = es_canon parentScope
            parentSubst = ec_subst parentCanon
            parentOpaque = ec_opaque parentCanon
            parentDerived = es_derived parentScope
            parentMark = es_mark parentScope
            rawEqPairs = [ (t1, t2)
                         | EPred _ (IsIn c [t1, t2]) <- allSuperExpl
                         , name c == CTypeclass idTypeEq ]

            reportImpossible origL origR =
                let (nl, nr) = niceTypes (origL, origR)
                in  err (pos, ETypeEqImpossible (pfpString nl) (pfpString nr))

            addRigidSub u rhs domSet curCanon =
                let th = ec_subst curCanon
                    th' = (u +-> rhs) @@ th
                in  if apSub th' rhs == rhs
                    then (buildEqCanon th' (ec_opaque_ec curCanon), S.insert u domSet)
                    else internalError ("TCMisc.enterEqScope: non-idempotent ec_subst: " ++
                                        ppReadable (u, rhs, th, th'))

            addOpaqueEq l' r' curCanon
                | kind l' == kind r'
                , not (isUnSatSyn l')
                , not (isUnSatSyn r')
                , all (`S.member` allBoundSet) (tv l')
                , all (`S.member` allBoundSet) (tv r') =
                    buildEqCanon (ec_subst curCanon)
                                 (EC.equate l' r' (ec_opaque_ec curCanon))
                | otherwise = curCanon

            decomposePair origL origR visPairs st@(curCanon, domSet, derList, derSet) (rawL, rawR) = do
                setTopEqScope (EqScope curCanon (reverse derList) (Just mark0) True)
                nl <- normT rawL
                nr <- normT rawR
                let l' = apEqSub curCanon nl
                    r' = apEqSub curCanon nr
                if l' == r' || S.member (l', r') visPairs
                  then return st
                  else if kind l' == KNum && kind r' == KNum
                  then case (l', r') of
                         (TCon (TyNum n1 _), TCon (TyNum n2 _)) | n1 /= n2 ->
                             reportImpossible origL origR
                         _ | all (`S.member` allBoundSet) (tv l')
                           , all (`S.member` allBoundSet) (tv r') ->
                             let pNum = IsIn clsNum [l', r']
                                 epNum = EPred (mkNumInstBody (predToType pNum)) pNum
                             in  if S.member pNum derSet
                                 then return st
                                 else return (curCanon, domSet, epNum : derList, S.insert pNum derSet)
                           | otherwise -> return st
                  else case (splitTAp l', splitTAp r') of
                         ((TCon tc1, as1), (TCon tc2, as2))
                           | isInjectiveTyCon tc1 && isInjectiveTyCon tc2 ->
                             if tc1 == tc2 && length as1 == length as2 &&
                                and (zipWith (\a b -> kind a == kind b) as1 as2)
                             then let visPairs' = S.insert (l', r') visPairs
                                  in  foldM (decomposePair origL origR visPairs') st (zip as1 as2)
                             else reportImpossible origL origR
                         _ ->
                             let canBindVar u rhs =
                                     S.member u allBoundSet &&
                                     not (S.member u domSet) &&
                                     kind u == kind rhs &&
                                     kind u /= KNum &&
                                     not (isUnSatSyn rhs) &&
                                     u `notElem` tv rhs &&
                                     all (`S.member` allBoundSet) (tv rhs) &&
                                     all (`S.notMember` domSet) (tv rhs)
                             in  case (l', r') of
                                   (TVar u, TVar v)
                                     | u == v -> return st
                                     | canBindVar u r' && canBindVar v l' ->
                                         -- Prefer eliminating an inner (topBound) skolem
                                         -- in favor of an enclosing skolem so expressions
                                         -- stay in outer terms without spurious T0161.
                                         let bindU = S.member u topBoundSet || not (S.member v topBoundSet)
                                             (canon', domSet') =
                                               if bindU
                                               then addRigidSub u r' domSet curCanon
                                               else addRigidSub v l' domSet curCanon
                                         in  return (canon', domSet', derList, derSet)
                                   (TVar u, _)
                                     | occursUnderInjective u r' -> reportImpossible origL origR
                                     | canBindVar u r' ->
                                         let (canon', domSet') = addRigidSub u r' domSet curCanon
                                         in  return (canon', domSet', derList, derSet)
                                   (_, TVar v)
                                     | occursUnderInjective v l' -> reportImpossible origL origR
                                     | canBindVar v l' ->
                                         let (canon', domSet') = addRigidSub v l' domSet curCanon
                                         in  return (canon', domSet', derList, derSet)
                                   _ ->
                                     return (addOpaqueEq l' r' curCanon, domSet, derList, derSet)

            nonEqExpl = [ p
                        | EPred _ p@(IsIn c _) <- allSuperExpl
                        , name c /= CTypeclass idTypeEq ]

            improveByGivenFDs st0@(curCanon0, _, derList0, _) = do
                setTopEqScope (EqScope curCanon0 (reverse derList0) (Just mark0) True)
                normGivens <- mapM (\(IsIn c ts) -> do
                                      ts' <- mapM normT ts
                                      return (IsIn c (map (apEqSub curCanon0) ts')))
                                   nonEqExpl
                let stepFD (mp, pairs) (IsIn c ts) =
                        foldl'
                          (\(m, acc) (rowIdx, bs) ->
                             let key = (tyConOf c, rowIdx, boolCompress (map not bs) ts)
                                 outs = boolCompress bs ts
                             in  case M.lookup key m of
                                   Nothing -> (M.insert key outs m, acc)
                                   Just prevOuts -> (m, zip prevOuts outs ++ acc))
                          (mp, pairs)
                          (zip [0 :: Int ..] (soundPreClassFDRows ai c))
                    (_, fdPairs) = foldl' stepFD (M.empty, []) normGivens
                st1 <- foldM (\acc pr@(t1, t2) -> decomposePair t1 t2 S.empty acc pr)
                             st0 (reverse fdPairs)
                foldM improveOneCoherentGiven st1 normGivens

            improveOneCoherentGiven curSt@(curCanon, _, curDerRev, _) pGiven = do
                outPairs <- probeCoherentGivenImprovement
                              pos ai allBound allBoundSet allExpl
                              curCanon (reverse curDerRev) (Just mark0) pGiven
                foldM (\acc pr@(t1, t2) -> decomposePair t1 t2 S.empty acc pr) curSt outPairs

            ecPairs ecVal =
                [ (m0, m)
                | (m0 : ms) <- EC.classes ecVal
                , m <- ms ]

            -- Each non-final round must strictly grow ec_subst's rigid domain
            -- (bounded by |allBoundSet|), merge/add non-self-expanding opaque
            -- equivalence classes, or add a distinct numeric equality over
            -- bound variables.  If mutually expanding open-ATF assumptions
            -- ever exceed maxRounds, report ETypeStackOverflow at pos.
            maxRounds = 2 * max (S.size allBoundSet) 8 + 32
            saturate !roundNo st@(curCanon, _, derList, derSet)
                | roundNo >= maxRounds = err (pos, ETypeStackOverflow)
                | otherwise = do
                    let sz0 = (sizeSubst (ec_subst curCanon),
                               length (ecPairs (ec_opaque_ec curCanon)),
                               S.size derSet)
                    st1@(curCanon1, _, _, _) <-
                        foldM (\acc pr@(t1, t2) -> decomposePair t1 t2 S.empty acc pr)
                              st
                              (rawEqPairs ++ ecPairs (ec_opaque_ec curCanon))
                    st2 <-
                        foldM (\acc pr@(t1, t2) -> decomposePair t1 t2 S.empty acc pr)
                              st1
                              (ecPairs (ec_opaque_ec curCanon1))
                    st3@(curCanon3, _, derList3, derSet3) <- improveByGivenFDs st2
                    let sz3 = (sizeSubst (ec_subst curCanon3),
                               length (ecPairs (ec_opaque_ec curCanon3)),
                               S.size derSet3)
                    if sz3 == sz0
                      then return (curCanon3, reverse derList3)
                      else saturate (roundNo + 1) st3

            initDomSet = S.fromList (getSubstDomain parentSubst)
            initDerSet = S.fromList [ p | EPred _ p <- parentDerived ]

        (finalCanon, finalDerived0) <-
            saturate 0 (parentCanon, initDomSet, reverse parentDerived, initDerSet)
        let normDerivedEP (EPred e (IsIn c ts)) = do
                setTopEqScope (EqScope finalCanon finalDerived0 (Just mark0) True)
                ts' <- mapM normT (apEqSub finalCanon ts)
                let p' = IsIn c (map (apEqSub finalCanon) ts')
                return (EPred (if e == mkNumInstBody (predToType (IsIn c ts))
                               then mkNumInstBody (predToType p')
                               else e)
                              p')
        finalDerived <- mapM normDerivedEP finalDerived0
        updSubst (trimSubst norm_trim)
        let newAnySubst = sizeSubst (ec_subst finalCanon) > sizeSubst parentSubst
            newAnyOpaque = M.size (ec_opaque finalCanon) > M.size parentOpaque
            parentDerSet = S.fromList [ p | EPred _ p <- parentDerived ]
            newOuterDerived =
                any (\(EPred _ p@(IsIn _ pts)) ->
                       S.notMember p parentDerSet &&
                       all (`S.notMember` topBoundSet) (tv pts))
                    finalDerived
            thisIntroduced =
                hasTopRefinement || newAnySubst || newAnyOpaque || newOuterDerived
            finalMark = if thisIntroduced then Just mark0 else parentMark
            finalHasLocal =
                es_has_local parentScope ||
                thisIntroduced ||
                length finalDerived /= length parentDerived
        setTopEqScope (EqScope finalCanon finalDerived finalMark finalHasLocal)

----
-- a::x is only used for error reporting
unify :: (PPrint a, PVPrint a, HasPosition a)
      => a -> Type -> Type -> TI ([VPred])
unify x t1 t2 = do
    let pos = getPosition x
    -- traceM("unify 1: " ++ ppReadable(t1, t2))
    s <- getSubst
    es <- getEqSubst
    mMark <- getEqMark
    bound_vars <- getBoundTVs
    let t1' = apEqSub es (apSub s t1)
        t2' = apEqSub es (apSub s t2)
    -- traceM("unify 2: " ++ ppReadable(t1', t2'))
    case mguScoped mMark bound_vars t1' t2' of
     Just (u,[])  -> do extSubst "unify" u; return []
     _ -> do
        t1'' <- normT t1'
        t2'' <- normT t2'
        s2 <- getSubst
        let t1''' = apEqSub es (apSub s2 t1'')
            t2''' = apEqSub es (apSub s2 t2'')
        -- traceM ("unify 3:\n" ++ ppReadable (t1''', t2'''))
        case mguScoped mMark bound_vars t1''' t2''' of
          Just (u,eqs)  ->
              do extSubst "unify" u
                 concatMapM (eqToVPred [] [pos]) eqs
          Nothing
            | isJust mMark
            , isJust (mgu bound_vars t1''' t2''') ->
                let subj = pfpString x
                    subj' = if "_tc" `isPrefixOf` subj then "" else subj
                in  err (pos, EOuterTyVarUntouchable subj')
            | otherwise ->
                let (nt1, nt2) = niceTypes (t1', t2')
                in  reportUnifyError bound_vars x nt1 nt2

eqToPred :: [Position] -> (Type, Type) -> TI Pred
eqToPred poss (t1, t2) = do
    mp <- tryATFClassPred t1 t2
    case mp of
      Just pred -> return pred
      Nothing -> do
        mp2 <- tryATFClassPred t2 t1
        case mp2 of
          Just pred -> return pred
          Nothing ->
            case kind t1 of
              KNum  -> do cls <- numEqCls; return $ IsIn cls [t1, t2]
              k     -> do symt <- getSymTab; return $ IsIn (clsTypeEq symt k) [t1, t2]

-- | Given an ATF application type and a target type, try to build the
-- corresponding class predicate.  For example, if atfType is @Elem x@
-- (from @class Container f e | f -> e where type Elem f = e@), and
-- targetType is @T@, this produces @Just (IsIn Container [x, T])@.
tryATFClassPred :: Type -> Type -> TI (Maybe Pred)
tryATFClassPred atfType targetType = do
    let (f, atfArgs) = splitTAp atfType
    case f of
      TCon (TyCon _ _ (TIatf { atf_class_id = clsId, atf_param_idxs = pIdxs
                              , atf_target_idx = tIdx }))
        | length atfArgs == length pIdxs -> do
        (cls, classArgs) <- mkATFClassPred "tryATFClassPred" atfType
                              clsId pIdxs tIdx atfArgs targetType
        return $ Just (IsIn cls classArgs)
      _ -> return Nothing

eqToVPred :: [PredAncestor] -> [Position] -> (Type, Type) -> TI [VPred]
eqToVPred ancs poss ty_eq = do
  p <- eqToPred poss ty_eq
  mkVPredNoNewPos $ addPredAncestors (mkPredWithPositions poss p) ancs

unifyNoEq :: (PPrint a, PVPrint a, HasPosition a)
          => [Char] -> a -> Type -> Type -> TI ()
unifyNoEq loc x t1 t2 = do
  ps <- unify x t1 t2
  when (not $ null ps) $
    internalError ("unexpected unification equalities (" ++ loc ++ "): " ++
                   ppReadable(t1, t2, ps))
  return ()

-----

reportUnifyError :: (PPrint a, PVPrint a, HasPosition a)
                 => [TyVar] -> a -> Type -> Type -> TI b
reportUnifyError bound_vars x orig_t1 orig_t2 =
    let
        def_err = defaultUnifyError x orig_t1 orig_t2

        -- readable versions for err msgs
        x'  = pfpReadable x
        orig_t1' = pfpReadable orig_t1
        orig_t2' = pfpReadable orig_t2

        -- return value mismatch
        err_res r1 r2 =
            err (getPosition x,
                 EFuncMismatchResult x' orig_t1' orig_t2'
                                     (pfpReadable r1) (pfpReadable r2))

        -- mismatch in the number of args
        err_wrong_arg_num n1 n2 =
            err (getPosition x,
                 EFuncMismatchNumArgs x' orig_t1' orig_t2' n1 n2 Nothing)

        -- mismatch in num of args, but we know where the first
        -- type mismatch occurred, so maybe the arg is missing there?
        err_wrong_arg_num_maybe_n n1 n2 startnum =
            err (getPosition x,
                 EFuncMismatchNumArgs x' orig_t1' orig_t2' n1 n2 (Just startnum))

        -- mismatch in the type of argument n
        err_arg_n num a1 a2 =
            err (getPosition x,
                 EFuncMismatchArgN x' orig_t1' orig_t2'
                                   num (pfpReadable a1) (pfpReadable a2))

        -- not expecting args
        err_no_args_expected =
            err (getPosition x,
                 EFuncMismatchNoArgsExpected x' orig_t1' orig_t2')

        -- expecting args, but given none
        err_args_expected n =
            err (getPosition x,
                 EFuncMismatchArgsExpected x' orig_t1' orig_t2' n)

        -- This allows more unification that would actually be allowed
        -- because it does not take into account substitutions from previous
        -- unifications.  Therefore a->a->a would match Bool->Int->Int.
        -- This is ok, because it will be reported with the default error.
        canUnify t1 t2 =
            case (mgu bound_vars t1 t2) of
                Nothing -> do -- call normT because unify does
                              t1' <- normT t1
                              t2' <- normT t2
                              case (mgu bound_vars t1' t2') of
                                  Nothing -> return False
                                  Just _  -> return True
                Just _  -> return True

        -- find the number of arguments expected by a type
        findNumArgs :: Type -> Integer
        findNumArgs t = genericLength $ fst $ getArrows t

        -- Try to find the specific mismatch, else report the default
        -- mismatch error on the entire original type.
        -- The 'n' is the number of args which matched so far.
        findMismatch n (TAp (TAp (TCon arr1) a1) r1) (TAp (TAp (TCon arr2) a2) r2)
                      | isTConArrow arr1 && isTConArrow arr2 = do
            b <- canUnify a1 a2
            if (b)
              then findMismatch (n+1) r1 r2
              else let num_args1 = n + 1 + findNumArgs r1
                       num_args2 = n + 1 + findNumArgs r2
                   in  if (num_args1 == num_args2)
                       then err_arg_n (n+1) a1 a2
                       else err_wrong_arg_num_maybe_n num_args1 num_args2 (n+1)
        findMismatch n (TAp (TAp (TCon arr1) a1) r1) t1 | isTConArrow arr1 =
            if (n == 0)
            then err_args_expected (1 + findNumArgs r1)
            else -- see if the return value matches?
                 err_wrong_arg_num (n + 1 + findNumArgs r1) n
        findMismatch n t1 (TAp (TAp (TCon arr2) a2) r2) | isTConArrow arr2 =
            if (n == 0)
            then err_no_args_expected
            else err_wrong_arg_num n (n + 1 + findNumArgs r2)
        findMismatch n t1 t2 =
            if (n == 0)
            then def_err
            else do b <- canUnify t1 t2
                    if (b)
                      then def_err -- couldn't find the mismatch
                      else err_res t1 t2
    in
        findMismatch 0 orig_t1 orig_t2

defaultUnifyError :: (HasPosition a, PPrint a, PVPrint a)
                  => a -> Type -> Type -> TI d
defaultUnifyError x t1 t2 =
    -- A temporary of the typechecker (newVar names them "_tctemp" and
    -- a number, which is not stable) means nothing to the user;
    -- suppress the subject and let the position locate the error.
    let subj = pfpReadable x
        isTmp str = case stripPrefix "_tctemp" str of
                      Just ds@(_:_) -> all isDigit ds
                      _ -> False
        subj' = if isTmp (filter (not . isSpace) subj) then "" else subj
    in  err (getPosition x,
             EUnify subj' (pfpReadable t1) (pfpReadable t2))

-----

-- unify e td (a `fn` rt)
unifyFnFrom :: (HasPosition a, HasPosition b, PPrint b, PVPrint b)
            => a -> b -> Type -> Type -> TI (Type, [VPred])
unifyFnFrom x e (TAp (TAp arr a) r) rt | arr == tArrow = do
    ps <- unify e r rt
    return (a, ps)
unifyFnFrom x e t rt = do
{-
  s <- getSubst
  case apSub s t of
   (TAp (TAp arr a) r) | arr == tArrow -> do
    unify e r rt
    return a
   _ -> do
-}
    v <- newTVar "unifyFnFrom" KStar x
    ps <- unify e t (v `fn` rt)
    return (v, ps)

-- unify e td (at `fn` r)
unifyFnTo :: (HasPosition a, HasPosition b, PPrint b, PVPrint b)
          => a -> b -> Type -> Type -> TI (Type, [VPred])
unifyFnTo x e (TAp (TAp arr a) r) at | arr == tArrow = do
    ps <- unify e a at
    return (r, ps)
unifyFnTo x e t at = do
{-
  s <- getSubst
  case apSub s t of
   (TAp (TAp arr a) r) | arr == tArrow -> do
    unify e a at
    return r
   _ -> do
-}
    v <- newTVar "unifyFnTo" KStar x
    ps <- unify e t (at `fn` v)
    return (v, ps)

-- because we merely break apart the type if it has function structure
-- and create new type variables only if it doesn't
-- we never do anything that might generate numeric equalities
-- unify e td (a `fn` r)
unifyFnFromTo :: (HasPosition a, HasPosition b, PPrint b, PVPrint b)
              => a -> b -> Type -> TI (Type, Type)
unifyFnFromTo x e (TAp (TAp arr a) r) | arr == tArrow = do
    return (a, r)
unifyFnFromTo x e t = do
{-
  s <- getSubst
  case apSub s t of
   (TAp (TAp arr a) r) | arr == tArrow -> do
    return (a, r)
   _ -> do
-}
    v <- newTVar "unifyFnFromTo" KStar x
    r <- newTVar "unifyFnFromTo" KStar x
    unifyNoEq "unifyFnFromTo" e t (v `fn` r)
    return (v, r)

-----

-- clean up synonyms and TCons when VPreds are made
-- they should not be re-introduced later (by predicate reduction)o
mkVPred :: Position -> PredWithPositions -> TI [VPred]
mkVPred pos p = do
    v <- newDict
    expTConPred (expandSynVPred $ VPred v (addPredPositions p [pos]))

mkVPredNoNewPos :: PredWithPositions -> TI [VPred]
mkVPredNoNewPos p = do
    v <- newDict
    expTConPred (expandSynVPred $ VPred v p)

-- entry point when we don't need synonyms reduced
-- mainly deriving and other places where we check reducibility
mkVPredFromPred :: [Position] -> Pred -> TI VPred
mkVPredFromPred poss p = do
  v <- newDict
  return (VPred v $ mkPredWithPositions poss p)

toPredWithPositions :: VPred -> PredWithPositions
toPredWithPositions (VPred _ p) = p

toPred :: VPred -> Pred
toPred p = removePredPositions (toPredWithPositions p)

vpIsPreClass :: VPred -> Bool
vpIsPreClass (VPred _ (PredWithPositions (IsIn cl _) _ _)) = isPreClass cl


-- Close a set of variables with respect to predicates and their functional
-- dependencies.
-- In otherwords: Extend a set of variables to includes all the variables
-- which depend on them, as indicated in a list of predicates.
closeFD :: [VPred] -> [TyVar] -> [TyVar]
closeFD ps vs =
    let ps' = map toPred ps
    in  closeFD_pred ps' vs

closeFD_pred :: [Pred] -> [TyVar] -> [TyVar]
closeFD_pred ps vs =
    let
        -- extend given one dependency
        step1 ts bs vars_in_set =
            let dependee_exprs  = (boolCompress (map not bs) ts)
                dependee_vars   = tv dependee_exprs
                dependent_exprs = (boolCompress bs ts)
                dependent_vars  = tv dependent_exprs
            in
                -- This intentionally includes situations where the dependee
                -- set is null
                if all (`elem` vars_in_set) dependee_vars
                then vars_in_set `union` dependent_vars
                else vars_in_set

        -- extend for all dependencies for a given predicate
        step p vars_in_set =
            let (IsIn c ts) = p
            in  foldr (step1 ts) vars_in_set (funDeps c)

        vs' = foldr step vs ps
    in
        -- recurse until no new vars are found
        if (length vs == length vs')
        then vs
        else closeFD_pred ps vs'

-------

-- Note that "t" can be a tuple of types, or list of types, or a predicate,
-- because class Types just means that "t" *contains* types.
niceTypes :: (Types t) => t -> t
niceTypes given_type =
        let
            -- Variables in the given "t"
            type_vars :: [TyVar]
            type_vars = tv given_type

            type_var_names = map (getIdString . getTyVarId) type_vars

            -- Make an inexaustible list of nice names
            from_a_to_z prefix = [prefix ++ [letter] | letter <- ['a'..'z']]
            inexhaustible_var_names =
                (map (:[]) ['a'..'z'] ++
                 concatMap from_a_to_z inexhaustible_var_names)

            -- Make the names end with an identifiable suffix
            new_inexhaustible_var_names =
                -- and rule out any existing names
                filter (`notElem` type_var_names) $
                map (\ s -> s ++ sAcute) inexhaustible_var_names

            -- Function to substitute in the new names
            subst_vars :: [TyVar] -> [String] -> [(TyVar, Type)]
            subst_vars (orig_var:rest_orig_vars)
                       new_names@(new_name:rest_new_names)
                | isNewTVar orig_var =
                    let new_id  =
                            -- preserve the "isNewTVar" property
                            setBadId $
                            mkId (getPosition orig_var) (mkFString new_name)
                        new_var = cTVarKind new_id (kind orig_var)
                    in  (orig_var, new_var) :
                        subst_vars rest_orig_vars rest_new_names
                | otherwise =
                    subst_vars rest_orig_vars new_names
            subst_vars [] _ = []
            subst_vars _ [] =
                internalError ("TCMisc.niceTypes: " ++
                               "inexhaustible name supply exhausted")

            -- Create a substitution pairing the existing vars with the new
            var_subst_pairs = subst_vars type_vars new_inexhaustible_var_names
            substitution = mkSubst var_subst_pairs
        in
            apSub substitution given_type

-------

-- The following code is for defaulting types when an explicit type
-- declaration is reached but for which type inference has inferred
-- more contexts than appear in the explicit type.  Any contexts which
-- have variables that appear in the base type result in "context too
-- weak" errors.  For multi-parameter type classes, if some variables
-- are not in the base type, we may want to default them, which could
-- cause the context to be resolved.

-- In the following code we define the classes that are defaultable
-- and how to compute potential default assignments from an
-- unsatisfied predicate. Defaulting can fill in, at most, one
-- "hole" (i.e. potentially ambiguous type variable) in a predicate.
-- Some classes (e.g. Literal) have multiple defaults worth trying
-- while others (e.g. BitExtend) need to compute the default from
-- the other arguments of the predicate.

-- Ideally, Pred.Class would have a field "getDefaults" that would replace
-- getStarDefaults / getNumDefaults, but we'd need syntax for specifying
-- the defaults for of a class (steal / extend the Haskell' proposal?)

-- If more than one class proposes defaults for a particular
-- ambiguous type variable, we currently intersect the proposed defaults
-- (which handles the PrimIndex/Literal/RealLiteral possible overlap with
-- no wasted work). In some cases (particularly if we made defaults more
-- general) it might be better to union the proposed defaults.

-- Classes with *-kind types which can be defaulted
getStarDefaults :: S.Set TyVar -> VPred -> [(TyVar, [Type])]
getStarDefaults fvs (VPred i (PredWithPositions (IsIn (Class {name=(CTypeclass cid)}) ts) _ _)) =
    case ts of
      [TVar v, _] | cid == idPrimIndex,
                     not (S.member v fvs) -> [(v, [tInteger, tNat noPosition])]
      [TVar v]    | cid == idLiteral,
                     not (S.member v fvs) -> [(v, [tInteger, tNat noPosition, tReal])]
      [TVar v]    | cid == idRealLiteral,
                     not (S.member v fvs) -> [(v, [tReal])]
      [TVar v, n] | cid == idSizedLiteral,
                     not (S.member v fvs) -> [(v, [TAp tBit n, TAp tUInt n, TAp tInt n])]
      [TVar v]    | cid == idStringLiteral,
                     not (S.member v fvs) -> [(v, [tString, tChar])]
      _ -> []

-- Classes with #-kind types which can be defaulted
getNumDefaults :: S.Set TyVar -> VPred -> [(TyVar, [Type])]
getNumDefaults fvs (VPred i (PredWithPositions (IsIn (Class {name=(CTypeclass cid)}) ts) _ _)) =
    case ts of
      [TVar v, t, _] | cid == idBitExtend,
                        not (S.member v fvs),
                        all (flip S.member $ fvs) (tv t) -> [(v, [t])]
      [t, TVar v, _] | cid == idBitExtend,
                        not (S.member v fvs),
                        all (flip S.member $ fvs) (tv t) -> [(v, [t])]
      [TVar v, t, _] | cid == idAdd,
                        not (S.member v fvs),
                        all (flip S.member $ fvs) (tv t) -> [(v, [cTNum 0 noPosition])]
      [t, TVar v, _] | cid == idAdd,
                        not (S.member v fvs),
                        all (flip S.member $ fvs) (tv t) -> [(v, [cTNum 0 noPosition])]
      _ -> []

getForceDefaults :: S.Set TyVar -> VPred -> [(TyVar, Type)]
getForceDefaults fvs (VPred i (PredWithPositions (IsIn (Class {name=(CTypeclass cid)}) ts) _ _)) =
    case ts of
      [TVar v]    | cid == idStringLiteral,
                     not (S.member v fvs) -> [(v, tString)]
      _ -> []

-- Takes
--   fixedVars = list of variables from the base type unioned with a
--       list of variables from the context (bound variables, assumptions)
--   givenPreds = explicit predicates provided by the user
--   unsatisfiedPreds = unsatisfied predicates on the base type
--
-- Then, the function identifies ambiguous variables in the predicates
-- and tries to default them.
--
-- It returns:
--   any unsatisfied predicates,
--   any bindings resulting from satisfying predicates, and
--   any remaining ambiguous type variables (which were not defaultable or
--       defaulting didn't succeed).
--
defaultClasses :: [TyVar] -> [EPred] -> [VPred] ->
                  TI ([VPred], SolvedBinds, [TyVar])
defaultClasses fixedVars0 givenPreds unsatisfiedPreds = do
   mMark <- getEqMark
   boundVars <- getBoundTVs
   let untouchableSet = S.fromList [ v | v <- concatMap tv unsatisfiedPreds
                                       , isUntouchable mMark boundVars v ]
       fixedVars = if S.null untouchableSet
                   then fixedVars0
                   else fixedVars0 ++ [ v | v <- S.toList untouchableSet
                                          , v `notElem` fixedVars0 ]
       -- all variables which are not ambiguous
       fixedVars_closed = closeFD unsatisfiedPreds fixedVars

       fixedVarsSet :: S.Set TyVar
       fixedVarsSet = S.fromList fixedVars_closed

       -- whether a substitution substitutes for a fixed variable
       -- (we use "fixedVars_closed" because we do not want to limit the
       -- fixed variables at all; we'd rather report an ambiguity error)
       subsFixedVar s = any (`S.member` fixedVarsSet) (getSubstDomain s)

       -- identify the ambiguous variables
       -- (we leave it to "handleAmbiguousContext" to filter out any ambig
       -- vars that are determined by other ambig vars)
       ambVarsSet :: S.Set TyVar
       ambVarsSet = S.fromList (concatMap tv unsatisfiedPreds) `S.difference` fixedVarsSet

       isAmbiguousVar v = S.member v ambVarsSet

       preds_with_vars :: [(VPred, [TyVar])]
       preds_with_vars = [(p, filter isAmbiguousVar (tv p)) | p <- unsatisfiedPreds ]

       -- produce a list of
       -- pairs of ambiguous vars and the preds they appear in
       vars_with_preds :: [(TyVar, [VPred])]
       vars_with_preds = M.toList . (M.fromListWith (++)) $
                             [(v,[p]) | (p, vs) <- preds_with_vars, v <- vs]

       preds_to_default = map fst preds_with_vars

       num_defaults  :: [(TyVar, [Type])]
       num_defaults  = concatMap (getNumDefaults  fixedVarsSet) preds_to_default

       star_defaults :: [(TyVar, [Type])]
       star_defaults = concatMap (getStarDefaults fixedVarsSet) preds_to_default

       defaultsMap :: M.Map TyVar [Type]
       defaultsMap = M.fromListWith (intersect) $ num_defaults ++ star_defaults

       -- Given a type variable, a list of predicates in which it
       -- appears, and a type to default to, substitute the default
       -- for the variable in the predicates and determine if "sat"
       -- succeeds for all predicates.  If so, return that substitution.
       -- If a substitution was found by a prior call, just pass its
       -- value through.
       tryDefault :: TyVar -> [VPred] -> (Maybe Subst) -> Type ->
                     TI (Maybe Subst)

       tryDefault i ps Nothing t =
           do
              let s = mkSubst [(i,t)]
                  ps' = apSub s ps

              (answer0, _) <- satMany (Just fixedVars) givenPreds [] emptySBs s ps'
              -- a candidate is accepted only if nothing is left, so
              -- the numeric residuals are decided under this candidate
              -- first (only the substitution of an accepted candidate
              -- is kept)
              answer <- solveNumericResiduals givenPreds answer0
              return $ case answer of
              -- we reject this default if it does not work for some pred
              -- or if it results in a substitution of a bound variable
                SolveResult [] _ s' | not $ subsFixedVar s' -> Just s'
                _ -> Nothing
       tryDefault i ps s@(Just _) t = return s

       tryDefaults :: Subst -> (TyVar, [VPred]) -> TI Subst
       tryDefaults subst (i,ps) =
           do
              let typesToTry = M.findWithDefault [] i defaultsMap
              r <- foldM (tryDefault i ps) Nothing typesToTry
              return $ case r of
                         Nothing -> subst
                         -- only merge agreements so we are (mostly)
                         -- order-independent
                         Just s -> mergeAgreements s subst

       -- take a new subst and the remaining unsatisfied preds, and simplify
       makeResult amb_set s ps = do
         -- see how many total preds are satisfied now
         -- this is different because we're trying to satisfy preds
         -- whether or not they contain ambiguous vars
         (remaining_ps, new_bindings)
             <- satisfyFV fixedVars givenPreds (apSub s ps)

         -- find the remaining ambiguous variables
         -- (this used to intersect the tyvars of the remaining preds with
         -- the original set of ambig vars, but that doesn't work after
         -- forcing, only after defaulting, so we do the real calculation)
         let new_fixedVarsSet = S.fromList (closeFD remaining_ps fixedVars)
             remaining_amb_set = S.fromList (concatMap tv remaining_ps)
                                     `S.difference` new_fixedVarsSet

         return (remaining_ps, new_bindings, remaining_amb_set)

   if (S.null ambVarsSet) then
           -- no defaulting to do
           return (unsatisfiedPreds, emptySBs, [])
       else do
            let s0 = nullSubst
            s1 <- foldM tryDefaults s0 vars_with_preds

            let defaulted_vars = getSubstDomain s1
            -- extend the substitution
            extSubst "defaultClasses" s1

            -- numeric defaulting is now an unknown-size error
            let mkNumError v
                    | v `elem` defaulted_vars = [(getPosition v, EUnknownSize)]
                    | otherwise = []
                msgs = nub $ concatMap (mkNumError . fst) num_defaults
            when (not $ null msgs) $ errs "defaultClasses unknown size" msgs

            -- simplify, given what we know
            (remaining_preds, new_bindings, remaining_amb_set)
                <- makeResult ambVarsSet s1 unsatisfiedPreds

            -- see if we need to force any preds
            let typesToForce = concatMap (getForceDefaults fixedVarsSet)
                                   remaining_preds
            if (null typesToForce)
              then return (remaining_preds,
                           new_bindings,
                           S.toList remaining_amb_set)
              else do
                -- otherwise, force these variables and simplify again
                (res_ps, res_bs, res_aset)
                    <-  makeResult remaining_amb_set
                                   (mkSubst typesToForce)
                                   remaining_preds
                -- XXX issue a warning that the types have been forced?
                return (res_ps, res_bs, S.toList res_aset)

-------

-- Given the fixed variables from the context (that is, any vars in
-- the assumptions and any bound vars) and a qualified type, determine
-- if any of the preds in the qualified type are unsatisfiable because
-- they contain variables not fixed by the caller.

checkForAmbiguousPreds :: Id -> [TyVar] -> Qual Type -> TI ()
checkForAmbiguousPreds i fvs1 qt = do
  -- in order to catch ambiguous variables arising from uses of TLog etc,
  -- expand such TCons into additional predicates
  (qs :=> t) <- expandTCons qt

  let
        -- the explicit predicates
        ps = map removePredPositions qs

        -- fixed vars from the base type
        fvs2 = tv t
        -- all fixed vars
        fvs = fvs1 `union` fvs2
        -- close the fixed vars over fundeps
        cfvs = closeFD_pred ps fvs

        -- ambiguous variables in the predicates
        amb_vars = tv ps \\ cfvs

        hasAmbigVar p = any (`elem` amb_vars) (tv p)

        -- ambiguous predicates
        amb_preds = filter hasAmbigVar ps

        -- pprint
        pfp :: (PPrint a, PVPrint a) => a -> Doc
        pfp = pfPrint PDReadable 0

        -- rename generated typevars with "a__", "b__", etc
        -- (names are only generated by TCon expansion)
        (amb_preds', amb_vars', t') =
            niceTypes (amb_preds, map TVar amb_vars, t)

  if (null amb_vars)
        then return ()
        else err (getPosition i,
                  EAmbiguousExplCtx (map pfp amb_vars')
                                    (map pfp amb_preds')
                                    (pfp t'))

expandTCons :: Qual Type -> TI (Qual Type)
expandTCons (orig_qs :=> orig_t) =
  let
      mkResult cls_id ts v = do
        symt <- getSymTab
        let cls = mustFindClass symt (CTypeclass cls_id)
            p = PredWithPositions (IsIn cls ts) [] []
        return ([p], v)

      expQual :: PredWithPositions -> TI ([PredWithPositions], PredWithPositions)
      expQual (PredWithPositions (IsIn c ts) poss anc) = do
        (qs, ts') <- mapM exp ts >>= return . apFst concat . unzip
        return (qs, PredWithPositions (IsIn c ts') poss anc)

      -- all TCon could be expanded as NumEq#(var,TC) but we go ahead and
      -- expand to the associate typeclass (is this better for err msgs?)
      exp :: Type -> TI ([PredWithPositions], Type)
      exp (TAp tc t)
          | tc == tLog = do v <- newTVar "expandTCons" KNum tc
                            mkResult idLog [t, v] v
          | tc == tExp = do v <- newTVar "expandTCons" KNum tc
                            -- There's no class for this, so use NumEq
                            mkResult idNumEq [v, TAp tc t] v
      exp (TAp (TAp tc t1) t2)
          | tc == tAdd = do v <- newTVar "expandTCons" KNum tc
                            mkResult idAdd [t1, t2, v] v
          | tc == tSub = do v <- newTVar "expandTCons" KNum tc
                            mkResult idAdd [t1, v, t2] v
          | tc == tMul = do v <- newTVar "expandTCons" KNum tc
                            mkResult idMul [t1, t2, v] v
          | tc == tDiv = do v <- newTVar "expandTCons" KNum tc
                            mkResult idDiv [t1, t2, v] v
          | tc == tMax = do v <- newTVar "expandTCons" KNum tc
                            mkResult idMax [t1, t2, v] v
          | tc == tMin = do v <- newTVar "expandTCons" KNum tc
                            mkResult idMin [t1, t2, v] v
      -- Associated type functions: expand like expTFun
      exp t0
          | let (f, as) = splitTAp t0,
            TCon (TyCon _ _ (TIatf { atf_class_id = clsId
                                   , atf_param_idxs = pIdxs
                                   , atf_target_idx = tIdx })) <- f,
            length as == length pIdxs = do
                cls <- findCls (CTypeclass clsId)
                v <- newTVar "expandTCons" (kind (csig cls !! tIdx)) t0
                (_, classArgs) <- mkATFClassPred "expandTCons" t0
                                    clsId pIdxs tIdx as v
                let p = PredWithPositions (IsIn cls classArgs) [] []
                return ([p], v)
      exp (TAp t1 t2) = do (ps1, t1') <- exp t1
                           (ps2, t2') <- exp t2
                           return (ps1 ++ ps2, TAp t1' t2')
      exp t = return ([], t)
  in
      do
        (new_qs1, orig_qs') <- mapM expQual orig_qs >>=
                                   return . apFst concat . unzip
        (new_qs2, orig_t') <- exp orig_t
        return ((new_qs1 ++ new_qs2 ++ orig_qs') :=> orig_t')


-------

-- Propagation of functional dependencies was more complex
-- before we required fundeps to be full. Now that we have,
-- propagateFunDeps just uses satisfy (for full fundeps,
-- propagation and matching are the same thing).

-- propagateFunDeps returns the supplied predicates updated with
-- any information learned by matching instances. It does not
-- drop any matched predicates because it doesn't bind dictionaries.
-- propagateFunDeps also returns the (possibly smaller) list of
-- unsatisfied predicates for use in fail-fast context reduction
-- (see updateContexts)
propagateFunDeps :: [VPred] -> TI ([VPred], [VPred])
propagateFunDeps ps0 =
  do
    s <- getSubst
    eqSub <- getEqSubst
    eps <- getAllSolvingExplPreds

    let ps = apEqSub eqSub (apSub s ps0)
    satTraceM("propagateFunDeps satisfy: " ++ ppReadable ps)

    -- SAT solving of numeric provisos isn't needed for propagating fundeps,
    -- so turn it off, since it appears to be expensive here
    flags <- getFlags
    setFlags (flags { useProvisoSAT = False })

    (ps_unsat, _) <- satisfy eps ps

    -- restore the flags
    setFlags flags

    s' <- getSubst
    return (apSub s' ps, ps_unsat)

-------

-- like "reducePred", but we want to differentiate between those which
-- don't reduce now (not enough type info yet) and those which could
-- never reduce (which we'll want to report an error about now, not later)
--
isReduciblePred :: VPred -> TI Bool
isReduciblePred (VPred i pp@(PredWithPositions p@(IsIn c ts) pos _)) |
    -- XXX for now, we don't consider Add, Max, Min, Log, Mul, Div, NumEq
    -- XXX (the "genInsts" of these classes doesn't handle "maybe reducible")
    (isPreClass c) = return True
isReduciblePred (VPred _ (PredWithPositions (IsIn c [t1, t2]) _ _))
    | name c == CTypeclass idTypeEq = do
        t1' <- normT t1
        t2' <- normT t2
        let canPossiblyEqual a b
                | a == b = True
                | (TCon tc1, as1) <- splitTAp a
                , (TCon tc2, as2) <- splitTAp b
                , isInjectiveTyCon tc1
                , isInjectiveTyCon tc2 =
                    tc1 == tc2 && length as1 == length as2 &&
                    and (zipWith canPossiblyEqual as1 as2)
                | otherwise = True
        return (canPossiblyEqual t1' t2')
isReduciblePred (VPred i pp@(PredWithPositions p@(IsIn c ts) pos anc)) = do
    ts' <- mapM normT ts
    ai <- getAllowIncoherent
    bvs <- getBoundTVs
    let p' = IsIn c ts'
        pp' = PredWithPositions p' pos anc
        v' = VPred i pp'
        -- Under ordered-clause fundep semantics, an instance whose input
        -- positions match but whose determined positions conflict makes
        -- the predicate unsatisfiable -- final, unless an earlier (more
        -- specific) instance could still be selected once the inputs
        -- refine, which is possible exactly when that earlier instance
        -- unifies with the predicate.  The walk mirrors reducePred:
        -- track whether any earlier instance unifies, and treat a
        -- conflict as conclusive only when none does.  Incoherent
        -- classes (and the legacy flag) retain fall-through, so a
        -- conflict is never conclusive for them.
        conflict_stops = not (outputFallThroughAllowed ai c)
        f _ [] = getAllSolvingExplPreds >>= g
        f unifiable_seen (i:is) = do
            (isReducible, may_capture) <- byInstIsReducible v' i
            -- if we discover that it could match or definitely
            -- does not match, then stop; otherwise, try the
            -- remaining instances
            case (isReducible) of
                Conflict | conflict_stops && not unifiable_seen
                           -- no instance can satisfy the predicate,
                           -- but a given is not an instance clause:
                           -- one in scope may still discharge it
                           -> getExplPreds >>= g
                         | otherwise
                           -- fall-through (or an earlier instance may
                           -- yet be selected): inconclusive, keep
                           -- walking
                           -> f unifiable_seen is
                Match () -> return True
                _       -> f (unifiable_seen || may_capture) is
        g [] = return False
        g (ep:eps) = do isReducible <- byExplPredIsReducible v' ep
                        case (isReducible) of
                            Match () -> return True
                            _       -> g eps
    let is' = genInsts c bvs Nothing p'
    r <- f False is'
    return r


-- Alongside the match result, report whether the instance could
-- still capture the predicate under refinement (a "could ever" test;
-- see earlierInstanceMayCapture) -- isReduciblePred uses it to
-- decide whether a later conflict is conclusive.
byInstIsReducible :: VPred -> Inst -> TI (Match (), Bool)
byInstIsReducible (VPred i p) ii = do
    (mv, Inst e _ (ps :=> h) _) <- newInst ii (getPredPositions p)
    bound_tyvars <- getBoundTVs
    let p_bare = removePredPositions p
    m <- matchTopIsReducible bound_tyvars h p_bare
    return (m, earlierInstanceMayCapture p_bare h)


-- This is like "matchTop" except that we need to try matching first
-- and if it fails, then we try unifying.  Also, when we try matching,
-- we need to differentiate between failure to match the non-fundep types
-- (which means we still have a chance of matching somewhere else) and
-- matching the non-fundep types but failing to match the dependent types
-- (which is an immediate error, because the fundeps should be unique).
-- Returns:
--  * Conflict if the predicate can be proven unsatisfiable (because
--    the fundeps don't match the selected instance)
--  * Match () if the predicate matches (or could, after refinement,
--    match) this instance
--  * NoMatch for no conclusion from this instance
--
-- In TI because the unify path must normalize type functions under
-- the trial substitution before judging the determined positions.
matchTopIsReducible :: [TyVar] -> Pred -> Pred -> TI (Match ())
matchTopIsReducible bound_tyvars p1@(IsIn c1 ts1) p2@(IsIn c2 ts2) =
  if c1 /= c2 || tyConOf c1 /= tyConOf c2 then
      return NoMatch
  else do
      mMark <- getEqMark
      let
          try_match :: [Bool] -> TI (Match ())
          try_match bs =
              let nbs = map not bs
                  v1 = (boolCompress nbs ts1)
                  v2 = (boolCompress nbs ts2)
                  -- whether the non-fundeps match
                  mv = matchList v1 v2
                  -- whether the non-fundeps unify: the question is "could
                  -- this instance still match after refinement?", so it
                  -- runs unguarded -- rigid variables are instantiable at
                  -- call sites, and the bound-variable guards would turn
                  -- "not yet" into "never"
                  uv = mguModal [] v1 v2
                  -- check if the fundeps unify, given a subst for the
                  -- non-fundeps (unguarded, as above).  Normalize type
                  -- functions under the trial substitution first: a
                  -- predicate arising from a derived instance's context
                  -- carries ATF applications of its inputs (e.g.
                  -- "AssocPred tag"), which only reduce once the
                  -- substitution grounds the inputs.  Comparing them
                  -- unreduced against the instance's ground outputs
                  -- misjudges a satisfiable-after-refinement predicate
                  -- as never reducible, and fail-fast context reduction
                  -- then reports a committed reduction's residual that
                  -- ordinary unification would have discharged.
                  check_fds s = do
                      fd1 <- mapM normT (apSub s (boolCompress bs ts1))
                      fd2 <- mapM normT (apSub s (boolCompress bs ts2))
                      return (isJust (mguModal [] fd1 fd2))
              in
                  case (mv) of
                    Nothing ->
                        -- doesn't match, so try unify
                        case (uv) of
                           Nothing -> return NoMatch
                           Just (s,ty_eqs) ->
                               let isQuantEq (TForall {}, TForall {}) = True
                                   isQuantEq _                        = False
                                   (quant_eqs, outer_eqs) = partition isQuantEq ty_eqs
                               -- Plain structural residuals without any deferred TForall
                               -- comparison (null quant_eqs) mean non-matching inputs as
                               -- before, without running normT in check_fds.
                               in  if not (null outer_eqs) && null quant_eqs
                                   then return NoMatch
                                   else do
                                     fds_ok <- check_fds s
                                     if not fds_ok
                                     then return NoMatch
                                     else if null outer_eqs
                                     then return (Match ())
                                     else do
                                         ls <- mapM (normT . apSub s . fst) outer_eqs
                                         rs <- mapM (normT . apSub s . snd) outer_eqs
                                         case mguModal [] ls rs of
                                           Nothing -> return NoMatch
                                           Just (_, rem_eqs) ->
                                               return $ if all (\(a, b) -> not (null (tv a)) || not (null (tv b))) rem_eqs
                                                        then Match ()
                                                        else NoMatch
                    Just s  ->
                        -- the inputs match: the shared row core renders
                        -- the conclusive answer (a conflict is final
                        -- pending the caller's earlier-unifiable check;
                        -- a pending quantified residual on flexible vars
                        -- remains reducible after refinement)
                        case matchFDRow mMark bound_tyvars matchList ts1 ts2 bs of
                          Match _  -> return (Match ())
                          Defer    -> do
                              fd1 <- mapM normT (apSub s (boolCompress bs ts1))
                              fd2 <- mapM normT (apSub s (boolCompress bs ts2))
                              let hasQuant = any hasTForall (fd1 ++ fd2)
                              return $ if hasQuant && mayUnifyScoped mMark bound_tyvars fd1 fd2
                                       then Match ()
                                       else NoMatch
                          Conflict -> return Conflict
                          NoMatch  -> return NoMatch
          -- the rows join as in firstMatch; stop at the first row that
          -- matches, since the remaining rows cannot change the answer
          -- the rows join as in firstMatch; stop at the first row that
          -- matches, since the remaining rows cannot change the answer
          rows conflict [] =
              return (if conflict then Conflict else NoMatch)
          rows conflict (bs:bss) = do
              m <- try_match bs
              case m of
                Match () -> return (Match ())
                Conflict -> rows True bss
                Defer    -> rows conflict bss
                NoMatch  -> rows conflict bss
      rows False (funDeps c1)


byExplPredIsReducible :: VPred -> EPred -> TI (Match ())
byExplPredIsReducible (VPred _ p) (EPred _ ep) = do
    bound_tyvars <- getBoundTVs
    return $
        matchExplPred bound_tyvars (removePredPositions p) ep


matchExplPred :: [TyVar] -> Pred -> Pred -> Match ()
matchExplPred bound_tyvars p1@(IsIn c1 ts1) p2@(IsIn c2 ts2) =
  if c1 /= c2 || tyConOf c1 /= tyConOf c2 then
      NoMatch
  else
      case (matchList ts1 ts2) of
          Just _  -> Match ()
          Nothing
            | any hasTForall (ts1 ++ ts2) && mayUnify bound_tyvars ts1 ts2 -> Match ()
            | otherwise -> NoMatch

-------

ownTyVars :: [Type] -> [TyVar]
ownTyVars = map getTV
  where getTV (TVar v) = v
        getTV t = internalError ("TCMisc.ownTyVars: " ++ ppReadable t)

-- Compute the scheme of field f on receiver type rt:
-- returns (hasOwnVarsOrPreds, eqPreds, fieldScheme, qualFieldId, monoFieldType).
polyFieldScheme :: (HasPosition a, PPrint a, PVPrint a)
                => a -> Type -> Id -> TI (Bool, [VPred], Scheme, Id, Type)
polyFieldScheme posSrc rt f = do
    rt' <- apSubTI rt >>= expandFullType
    (f' :>: sc, _, n) <- findFields rt' f
    (qs :=> t', ts) <- freshInst "B" f sc
    (t_res, eq_ps) <- unifyFnTo f posSrc t' rt'
    s <- getSubst
    let own = ownTyVars (drop n ts)
        isPolyOrQual = not (null own && null qs)
        fQt = apSub s (qs :=> t_res)
        fsc = quantifyInOrderWithVis (visibleOwnCount sc n own fQt) own fQt
    return (isPolyOrQual, eq_ps, fsc, f', t_res)

-- Bind pattern variables to a polymorphic or proviso-bearing field scheme,
-- rejecting nested constructor, struct, or literal patterns (including
-- rmPatLit-generated variables) with T0172.
polyPatVars :: Id -> Scheme -> CPat -> TI [Assump]
polyPatVars _ _  (CPAny {}) = return []
polyPatVars f sc (CPVar x)
    | isBadId x =
        err (getPosition x, EPolyFieldPattern (pfpString f))
    | otherwise = return [x :>: sc]
polyPatVars f sc (CPAs x p) = do
    as <- polyPatVars f sc p
    return ((x :>: sc) : as)
polyPatVars f _  p = err (getPosition p, EPolyFieldPattern (pfpString f))

-- Instantiate a struct (or type alias naming a struct) with fresh type
-- variables for its unapplied parameters, preserving concrete arguments
-- supplied by a type synonym (such as `type Fixed = R Bool`).
instantiateStructType :: Id -> TyCon -> TI Type
instantiateStructType origId tyc@(TyCon _ (Just k) (TIstruct {})) = do
    let mkTS t KStar = return t
        mkTS t (Kfun ka kr) = do
            v <- newTVar "instantiateStructType" ka origId
            mkTS (TAp t v) kr
        mkTS _ k_bad = internalError ("TCMisc.instantiateStructType: " ++ ppReadable k_bad)
    r <- getSymTab
    case findType r origId of
      Just (TypeInfo (Just origQId) kc _ ts@(TItype _ _) pkg) -> do
        recordPackageUse pkg
        st0 <- mkTS (TCon (TyCon origQId (Just kc) ts)) kc
        let st1 = expandSyn st0
        case leftTyCon st1 of
          Just tyc' | tyc' == tyc -> return st1
          _ -> mkTS (TCon tyc) k
      _ -> mkTS (TCon tyc) k
instantiateStructType _ tc =
    internalError ("TCMisc.instantiateStructType: non-struct " ++ ppReadable tc)

-- Convert an AST TForall's binder list and qualified body into a Scheme.
forallScheme :: [TyVar] -> CQType -> TI Scheme
forallScheme vs (CQType cps body) = do
    let convCP (CPred c args) = do
            let cid = typeclassId c
            cls <- if cid == idTypeEq || isTypeEqDictId cid
                   then case args of
                          (t1 : _) ->
                            case kind t1 of
                              KNum -> numEqCls
                              k    -> do symt <- getSymTab
                                         return (clsTypeEq symt k)
                          [] -> internalError ("TCMisc.forallScheme: empty TypeEq args")
                   else findCls c
            return (mkPredWithPositions [] (IsIn cls args))
    qs <- mapM convCP cps
    return (quantifyInOrder vs (qs :=> body))

-- Convert a grounded dictionary field type (TypeEq, NumEq, or a user/Prelude
-- class application) into the corresponding Pred.
dictTypeToPred :: Type -> TI Pred
dictTypeToPred ty0 = do
    let ty = expandSyn ty0
        (headTy, argTys) = splitTAp ty
    case headTy of
      TCon (TyCon tcId _ _)
        | tcId == idTypeEq || isTypeEqDictId tcId ->
            case argTys of
              [t1, t2] ->
                case kind t1 of
                  KNum -> do cls <- numEqCls
                             return (IsIn cls [t1, t2])
                  k    -> do symt <- getSymTab
                             return (IsIn (clsTypeEq symt k) [t1, t2])
              _ -> internalError ("TCMisc.dictTypeToPred: bad TypeEq arity: " ++ ppReadable ty)
        | otherwise -> do
            cls <- findCls (CTypeclass tcId)
            return (IsIn cls argTys)
      _ -> internalError ("TCMisc.dictTypeToPred: unexpected dictionary type: " ++ ppReadable ty)

-------
