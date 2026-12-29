{-# LANGUAGE CPP #-}
module TIMonad(
        TI,
        apSubTI, apEqSubTI,
        CATFCache, mergeCATFCaches, CATFKeys,
        TIResult(..), runTI, err, errs, twarn, handle, tiTry,
        getAllowIncoherent, maskAllowIncoherent,
        getFlags, setFlags, getSymTab,
        getSubst, clearSubst, extSubst, updSubst,
        newTVar, newTVarId, peekTyVarNum, isNewTVar, newDict, newVar,
        freshInst,
        VPred(..), getVPredPositions, expandSynVPred,
        EPred(..), Infer2, CheckT, TaskCheckT,
        EqCanon(..), emptyEqCanon, isNullEqCanon, buildEqCanon, EqCanonTypes(..),
        EqScope(..), emptyEqScope, runSpeculativeTI,
        getEqSubst, getParentEqSubst, getEqMark, getTopEqScope, getParentEqScope, setTopEqScope,
        getBoundTVs, getTopBoundTVs, addBoundTVs, popBoundTVs,
        getExplPreds, getTopExplPreds, getAllSolvingExplPreds, getExplPredsForTIExpl,
        hasActiveExplPreds, addExplPreds, popExplPreds, withParentExplFrame, mkEPred,
        getNumProven, getNumRefuted, addNumDecided,
        errorAtId, findCons, findConsInfo, findTyCon, findFields, findCls,
        bitCls,
        literalCls, realLiteralCls, sizedLiteralCls, stringLiteralCls,
        numEqCls,
        updAssumpPos,
        recordPackageUse, recordATFResult, recordATFUnpublished,
        incrementSatStack, decrementSatStack, getSatStack, mkTSSatElement, TSSatElement,
              pushSatStackContext, popSatStackContext
        , tiRecoveringFromError
        , tiRecoveringFromErrorxx
        , disambiguateStruct
        ) where

#if defined(__GLASGOW_HASKELL__) && (__GLASGOW_HASKELL__ >= 804)
import Prelude hiding ((<>))
#endif

import PFPrint
import FStringCompat(getFString)
import Id
import IdPrint
import Position
import CSyntax(CExpr(..))
import CType
import Error(internalError, EMsg, WMsg, EMsgs(..), ErrMsg(..))
import Flags(Flags, maxTIStackDepth)
import Subst
import Changed(Changed(..), changed2, changedOrId)
import Pred
import Scheme
import Assump
import SymTab
import PreIds(idBits, idLiteral, idRealLiteral, idSizedLiteral,
              idStringLiteral, idNumEq)
import StdPrel(isInjectiveTyCon)
import Control.Monad(when)
import Control.Monad.Except(ExceptT, runExceptT, throwError, catchError)
import Control.Monad.State(State, StateT, runState, runStateT,
                           lift, gets, get, put, modify)
import Data.List(isPrefixOf, minimumBy)
import qualified Data.List as List
import Data.Ord(comparing)
import qualified Data.Map as M
import qualified Data.Set as S
import qualified EquivalenceClass as EC
import Util(headOrErr, tailOrErr)

-------

import Debug.Trace(traceM)
import IOUtil(progArgs)

doVarTrace, doSubstTrace, doBoundCheck, dontTrim :: Bool
doVarTrace = elem "-trace-tcvar" progArgs
doSubstTrace = elem "-trace-type-extsubst" progArgs
-- Invariant check (development): a bound (rigid) type variable has
-- exactly one binder -- its quantifier -- so it must never appear in
-- the domain of a substitution extension.  The unifier's guards and
-- the deferral of instances in instance matching are supposed to
-- guarantee this; this check enforces it at the single choke point
-- where unification results enter the monad state.
doBoundCheck = elem "-check-subst-bound" progArgs
dontTrim = elem "-trace-skip-trim" progArgs

-------

-- typechecking state that persists across errors
data TStatePersistent = TStatePersistent {
   tsFlags :: Flags,
   tsSymTab :: SymTab, -- symbol table
   tsNextTyVar :: !Int, -- index of the next generated tyvar
   tsRecoveredErrors :: [EMsg],
     -- accumulated error messages from which we have recovered
   -- whether TI monad allows general incoherent instance matches
   -- or only for marked typeclasses
   tsAllowIncoherent :: Bool,
   tsWarns :: [WMsg], -- accumulated warning messages
   tsUsedPackages :: S.Set Id, -- packages from which symbols were used
   -- Package-wide cache of coherent, assumption-free ground associated-type
   -- projections `(atfId, closedParams) -> closedTarget`.  Entries must contain
   -- zero type variables (whose source names are not unique across definitions),
   -- must be proven with zero local `EPred` assumptions active, and must come
   -- from a closed proof subtree with no incoherent or open-recursive bindings.
   tsATFCache :: CATFCache,
   -- The keys of the ground associated-type applications that this package
   -- resolved by an instance in a proof that does not qualify for
   -- tsATFCache.  Elaboration of this package takes no imported cache entry
   -- for them: it resolves them in its own instance environment.
   tsATFUnpublished :: CATFKeys
}

type CATFCache = M.Map (Id, [Type]) Type

type CATFKeys = S.Set (Id, [Type])

mergeCATFCaches :: CATFCache -> CATFCache -> CATFCache
mergeCATFCaches = M.union

-- Canonical rewriter for an active equality scope: combines an idempotent
-- rigid variable substitution (ec_subst) with a whole-term canonical
-- representative map (ec_opaque) for opaque/non-injective equalities such as
-- TypeEq (TStrCat a b) (TStrCat c d) or TypeEq (f x) (f y).
data EqCanon = EqCanon {
    ec_subst     :: !Subst,
    ec_opaque    :: !(M.Map Type Type),
    ec_opaque_ec :: !(EC.EquivClasses Type)
}

emptyEqCanon :: EqCanon
emptyEqCanon = EqCanon nullSubst M.empty EC.empty

isNullEqCanon :: EqCanon -> Bool
isNullEqCanon (EqCanon s mp _) = isNullSubst s && M.null mp

buildEqCanon :: Subst -> EC.EquivClasses Type -> EqCanon
buildEqCanon th ecRaw =
    let normMember t = expandSyn (if isNullSubst th then t else apSub th t)
        reEquateCls acc cls =
            case map normMember cls of
              (m0 : ms) -> List.foldl' (\e m -> if m == m0 then e else EC.equate m0 m e) acc ms
              []        -> acc
        ecNorm = List.foldl' reEquateCls EC.empty (EC.classes ecRaw)
        isATFRoot t =
            case splitTAp t of
              (TCon (TyCon _ _ (TIatf {})), _) -> True
              _ -> False
        hasInjHead t =
            case splitTAp t of
              (TCon tc, _) -> isInjectiveTyCon tc
              _ -> False
        isTAp (TAp _ _) = True
        isTAp _         = False
        typeSize (TAp f a) = 1 + typeSize f + typeSize a
        typeSize (TForall bvs (CQType ps b)) =
            1 + length bvs + sum [ 1 + sum (map typeSize ts) | CPred _ ts <- ps ] + typeSize b
        typeSize _ = 1
        cmpIdLex i1 i2 =
            compare (getIdBaseString i1, getIdQualString i1)
                    (getIdBaseString i2, getIdQualString i2)
        cmpList _ [] [] = EQ
        cmpList _ [] _  = LT
        cmpList _ _  [] = GT
        cmpList f (x:xs) (y:ys) =
            case f x y of
              EQ -> cmpList f xs ys
              o  -> o
        cmpTyVarLex (TyVar i1 n1 k1) (TyVar i2 n2 k2) =
            compare (n1, getIdBaseString i1, getIdQualString i1, k1)
                    (n2, getIdBaseString i2, getIdQualString i2, k2)
        cmpTyConLex (TyCon i1 k1 _) (TyCon i2 k2 _) =
            case cmpIdLex i1 i2 of
              EQ -> compare k1 k2
              o  -> o
        cmpTyConLex (TyStr s1 _) (TyStr s2 _) = compare (getFString s1) (getFString s2)
        cmpTyConLex c1 c2 = compare c1 c2
        cmpTypeLex (TCon c1) (TCon c2) = cmpTyConLex c1 c2
        cmpTypeLex (TCon _)  _         = LT
        cmpTypeLex _         (TCon _)  = GT
        cmpTypeLex (TVar v1) (TVar v2) = cmpTyVarLex v1 v2
        cmpTypeLex (TVar _)  _         = LT
        cmpTypeLex _         (TVar _)  = GT
        cmpTypeLex (TGen _ n1) (TGen _ n2) = compare n1 n2
        cmpTypeLex (TGen _ _)  _           = LT
        cmpTypeLex _           (TGen _ _)  = GT
        cmpTypeLex (TAp f1 a1) (TAp f2 a2) =
            case cmpTypeLex f1 f2 of
              EQ -> cmpTypeLex a1 a2
              o  -> o
        cmpTypeLex (TAp _ _)   _           = LT
        cmpTypeLex _           (TAp _ _)   = GT
        cmpTypeLex (TForall vs1 (CQType ps1 b1)) (TForall vs2 (CQType ps2 b2)) =
            let cmpP (CPred (CTypeclass c1) ts1) (CPred (CTypeclass c2) ts2) =
                    case cmpIdLex c1 c2 of
                      EQ -> cmpList cmpTypeLex ts1 ts2
                      o  -> o
            in  case cmpList cmpTyVarLex vs1 vs2 of
                  EQ -> case cmpList cmpP ps1 ps2 of
                          EQ -> cmpTypeLex b1 b2
                          o  -> o
                  o  -> o
        cmpTypeLex (TForall _ _) _         = LT
        cmpTypeLex _         (TForall _ _) = GT
        cmpTypeLex (TDefMonad _) (TDefMonad _) = EQ
        occursProperSubterm needle haystack =
            needle /= haystack && hasSub haystack
          where
            hasSub t = t == needle || case t of
                                        TAp f a -> hasSub f || hasSub a
                                        _       -> False
        repTuple cls t =
            (any (\x -> occursProperSubterm x t) cls,
             isATFRoot t,
             not (hasInjHead t),
             isTAp t,
             not (null (tv t)),
             typeSize t)
        cmpRep cls t1 t2 =
            case comparing (repTuple cls) t1 t2 of
              EQ -> cmpTypeLex t1 t2
              o  -> o
        addCls mp cls =
            case cls of
              (_ : _ : _) ->
                  let rep = minimumBy (cmpRep cls) cls
                  in  List.foldl' (\m x -> if x == rep || hasInjHead x || occursProperSubterm x rep
                                      then m
                                      else M.insert x rep m)
                             mp cls
              _ -> mp
        opaqueMap = List.foldl' addCls M.empty (EC.classes ecNorm)
    in  EqCanon th opaqueMap ecNorm

-- One frame of local equality assumptions, pushed and popped together
-- with the matching frame of tsExplPreds.
-- Invariants:
--   * ec_subst (es_canon) is idempotent and cumulative across enclosing scopes;
--     its domain contains only rigid bound TyVars (never unification metavariables).
--   * ec_opaque (es_canon) rewrites whole non-injective/opaque terms to their
--     equivalence-class canonical representative without projecting onto arguments.
--   * es_derived holds cumulative EPreds (such as NumEq obligations decomposed
--     from compound TypeEq givens) backed by mkNumInstBody dictionaries.
--   * es_mark is Just m whenever this scope or an enclosing scope introduced
--     local equality or refinement assumptions; all unsolved metavariables with
--     tv_num < m (and outside bound_tyvars) are untouchable inside the scope.
data EqScope = EqScope {
    es_canon     :: !EqCanon,
    es_derived   :: [EPred],
    es_mark      :: !(Maybe Int),
    es_has_local :: !Bool
}

emptyEqScope :: EqScope
emptyEqScope = EqScope {
    es_canon     = emptyEqCanon,
    es_derived   = [],
    es_mark      = Nothing,
    es_has_local = False
}

-- typechecking state that is restored in case of error
data TStateRecover = TStateRecover {
  tsCurSubst :: !Subst, -- current substitution
  -- stack of bound tyvars (list of lists for stuff bound at each level)
  tsBoundTyVarStack :: [[TyVar]],
  tsExplPreds :: [[EPred]],
  tsEqScopes :: [EqScope],
  tsSatStack :: TSSuperSatStack,
  -- numeric predicates already decided by the proviso SAT solver in
  -- this definition, so repeated queries are answered from here
  -- rather than re-posed
  tsNumProven :: !(S.Set Pred),
  tsNumRefuted :: !(S.Set Pred)
}

type TSSatElement = EPred

mkTSSatElement :: (Maybe [TyVar]) -> [EPred] -> VPred -> TSSatElement
-- this solves a VPred in a circular way by simply assigning the
-- variable to the pred.  We still will need to solve the pred "p".
-- It is useful when there is recursion, where the solved "p" will
-- refer right back to this predicate.
mkTSSatElement _ _ (VPred i (PredWithPositions p _ _)) = EPred (CVar i) p

type TSSatStack = SizedStack TSSatElement
type TSSuperSatStack = SizedStack TSSatStack

-- a stack that keeps track of its depth
data SizedStack a = SizedStack Int [a]

mkSizedStack :: [a] -> SizedStack a
mkSizedStack v = SizedStack (length v) v

sizedStackPush
  :: ( Monad m
#if !defined(__GLASGOW_HASKELL__) || (__GLASGOW_HASKELL__ >= 808)
     , MonadFail m
#endif
     ) => Int -> SizedStack a -> a -> m (SizedStack a)
sizedStackPush maxStackDepth (SizedStack size stack) x =
    if ( size >= maxStackDepth )
        then fail "stack overflow"
        else return (SizedStack (succ size) (x:stack))

sizedStackPop :: SizedStack a -> SizedStack a
sizedStackPop (SizedStack size (_:rest)) =
    SizedStack (pred size) rest
sizedStackPop _ = internalError "sizedStackPop: stack underflow"

sizedStackPeek :: SizedStack a -> a
sizedStackPeek (SizedStack size (x:_)) = x
sizedStackPeek _ = internalError "sizedStackPeek: stack underflow"

sizedStackModify :: SizedStack a -> (a -> a) -> SizedStack a
sizedStackModify (SizedStack size (x:rest)) f =
    SizedStack size ((f x):rest)
sizedStackModify _ _ = internalError "sizedStackModify: stack underflow"

-- state/error monad with bsc error messages and hidden TState
type TI = StateT TStateRecover (ExceptT EMsgs (State TStatePersistent))

-- apply the current substitution to something
apSubTI :: (Types a) => a -> TI a
apSubTI x = do
              subst <- getSubst
              return (apSub subst x)

-- Rewrite whole non-injective/opaque terms to their canonical equivalence-class
-- representatives, preserving sharing on unchanged subtrees.  Every recursive
-- step along `rep` inserts a new key `t1` of `mp` into `vis`, so `depth` is
-- bounded by `M.size mp`.
rewriteOpaqueType :: M.Map Type Type -> Type -> Type
rewriteOpaqueType mp t0
    | M.null mp = t0
    | otherwise = changedOrId (go (0 :: Int) S.empty) t0
  where
    maxDepth = M.size mp
    stepAp f a = expandSyn (normTAp f a)
    go depth vis t
        | depth > maxDepth =
            internalError ("TIMonad.rewriteOpaqueType: exceeded map size bound: " ++
                           ppReadable (depth, maxDepth, t))
        | S.member t vis = Unchanged
        | otherwise =
            let subC = case t of
                         TAp f a -> changed2 stepAp f a (go depth vis f) (go depth vis a)
                         _       -> Unchanged
                t1 = case subC of
                       Changed x -> x
                       Unchanged -> t
            in  case M.lookup t1 mp of
                  Just rep
                    | rep /= t1
                    , not (S.member t1 vis)
                    , not (S.member rep vis) ->
                        case go (depth + 1) (S.insert t1 vis) rep of
                          Changed rep' -> Changed rep'
                          Unchanged    -> Changed rep
                  _ -> subC

class EqCanonTypes a where
    apEqSub :: EqCanon -> a -> a

instance EqCanonTypes Type where
    apEqSub ec@(EqCanon s mp _) t0
        | isNullEqCanon ec = t0
        | M.null mp        = expandSyn (apSub s t0)
        | isNullSubst s    = rewriteOpaqueType mp (expandSyn t0)
        | otherwise        = rewriteOpaqueType mp (expandSyn (apSub s t0))

instance EqCanonTypes Pred where
    apEqSub ec p@(IsIn c ts)
        | isNullEqCanon ec = p
        | otherwise        = IsIn c (map (apEqSub ec) ts)

instance EqCanonTypes PredWithPositions where
    apEqSub ec pwp@(PredWithPositions p poss anc)
        | isNullEqCanon ec = pwp
        | otherwise        = PredWithPositions (apEqSub ec p) poss anc

instance EqCanonTypes VPred where
    apEqSub ec vp@(VPred i pwp)
        | isNullEqCanon ec = vp
        | otherwise        = VPred i (apEqSub ec pwp)

instance EqCanonTypes EPred where
    apEqSub ec ep@(EPred e p)
        | isNullEqCanon ec = ep
        | otherwise        = EPred e (apEqSub ec p)

instance EqCanonTypes a => EqCanonTypes [a] where
    apEqSub ec xs
        | isNullEqCanon ec = xs
        | otherwise        = map (apEqSub ec) xs

instance EqCanonTypes a => EqCanonTypes (SizedStack a) where
    apEqSub ec st@(SizedStack n xs)
        | isNullEqCanon ec = st
        | otherwise        = SizedStack n (apEqSub ec xs)

apEqSubTI :: (EqCanonTypes a) => a -> TI a
apEqSubTI x = do
    es <- getEqSubst
    return (apEqSub es x)

runSpeculativeTI :: TI a -> TI (Maybe a)
runSpeculativeTI m = do
    rec0 <- get
    pers0 <- lift get
    res <- (Just <$> m) `catchError` (\_ -> return Nothing)
    pers1 <- lift get
    put rec0
    lift $ put (pers0 { tsNextTyVar = tsNextTyVar pers1 })
    return res

initPersistentState :: Flags -> Bool -> SymTab -> TStatePersistent
initPersistentState flags ai s = TStatePersistent {
    tsFlags = flags,
    tsSymTab = s,
    tsNextTyVar = 1000,
    tsWarns = [],
    tsAllowIncoherent = ai,
    tsRecoveredErrors = [],
    tsUsedPackages = S.empty,
    tsATFCache = M.empty,
    tsATFUnpublished = S.empty
  }

initRecoverState :: TStateRecover
initRecoverState = TStateRecover {
    tsCurSubst = nullSubst,
    tsBoundTyVarStack = [],
    tsExplPreds = [],
    tsEqScopes = [],
    tsSatStack = mkSizedStack [mkSizedStack []],
    tsNumProven = S.empty,
    tsNumRefuted = S.empty
  }

data TIResult a = TIResult {
    tiResult       :: Either [EMsg] a,
    tiWarnings     :: [WMsg],
    tiUsedPackages :: S.Set Id,
    tiATFCache     :: CATFCache,
    tiATFUnpublished :: CATFKeys
  }

runTI :: Flags -> Bool -> SymTab -> TI a -> TIResult a
runTI flags ai s m = TIResult {
    tiResult       = mkFinalResult result rec_errors,
    tiWarnings     = tsWarns pState,
    tiUsedPackages = tsUsedPackages pState,
    tiATFCache     = tsATFCache pState,
    tiATFUnpublished = tsATFUnpublished pState
  }
  where (result, pState) = runTIState flags ai s m
        rec_errors = tsRecoveredErrors pState

runTIState :: Flags -> Bool -> SymTab -> TI a ->
              (Either EMsgs (a, TStateRecover), TStatePersistent)
runTIState flags ai s m = runState error_run (initPersistentState flags ai s)
  where error_run = runExceptT (runStateT m initRecoverState)

mkFinalResult :: Either EMsgs (a, TStateRecover) -> [EMsg] -> Either [EMsg] a
mkFinalResult result rec_errors =
    case result of
      Left es -> Left (errmsgs es ++ rec_errors)
      Right (answer, _) ->
          case rec_errors of
            [] -> Right answer
            es -> Left es

-- Add an error from which we have recovered to the accumulating list of
-- such errors.  If you forget to call this function in your error handler
-- (i.e., second argument to catchError), the error will be ignored and
-- the TI Monad will succeed.
accumulateError :: EMsgs -> TI ()
accumulateError es = do
  -- traceM "hello accumulateError"
  lift (modify addError)
  -- list might have poor time complexity when building
  -- this kind of concatenation. XXX
  -- Possibly explore "finger trees" in the future.
  where addError s = s { tsRecoveredErrors = (tsRecoveredErrors s) ++ (errmsgs es) }

-- XXX maybe someday get rid of the next two functions and replace them with
-- throwError.  But throwError requires importing Control.Monad.Error
err :: EMsg -> TI a
err e = throwError (EMsgs [e])

errs :: String -> [EMsg] -> TI a
errs tag [] = internalError ("TIMonad errs: no errors - " ++ tag)
errs tag es = throwError (EMsgs es)

tiRecoveringFromError :: Types a => TI a -> TI a -> TI a
tiRecoveringFromError = tiRecoveringFromError'
                        -- tiRecoveringFromErrorxx

tiRecoveringFromError' :: Types a => TI a -> TI a -> TI a
tiRecoveringFromError' do_something create_fake_output = do
  oldState {- :: TStateRecover -} <- get
  catchError
     (if dontTrim then do_something else
          (do
       -- the SUCCESS path

       -- getPosition noPosition == noPosition
       -- via "instance HasPosition Position"
            (dummy, _) <- newTVarId "tiRecoveringFromError" KStar noPosition
            answer <- do_something

           {-
             The reason we trimSubst on success is twofold:
             1. As a sanity check to make sure that no type information
             is leaking out of the "do_something" code, and that this
             error recovery framework is sound.
             2. Performance (memory) improvement.
             The reason we getSubst and apSub is if a certain type
             variable is generated in do_something, we do not want
             to trim it away, but force (apSub) it into the returned value.
             (after consultation with Ravi.)
            -}
            s <- getSubst
            updSubst (trimSubst dummy)
            return (apSub s answer)
          ))
     (\es ->
          -- the FAIL path

          do accumulateError es
             put oldState
             -- create_fake_output usually returns some bogus
             -- return value simulating the output of "do_something"
             create_fake_output
     )

-- Run a check that the caller can run again later.  If the check reports
-- an error that "again" accepts (whether it fails with it or recovers from
-- it), everything that the check did is undone and Nothing is returned;
-- only the numbering of new type variables goes on.  Other failures are
-- passed on.
tiTry :: (EMsg -> Bool) -> TI a -> TI (Maybe a)
tiTry again m = do
  rec0 <- get
  pers0 <- lift get
  let undo = do pers1 <- lift get
                put rec0
                lift (put (pers0 { tsNextTyVar = tsNextTyVar pers1 }))
                return Nothing
      numOld = length (tsRecoveredErrors pers0)
  r <- catchError (fmap Right m) (return . Left)
  case r of
    Left es | any again (errmsgs es) -> undo
            | otherwise -> throwError es
    Right x -> do
      pers1 <- lift get
      if any again (drop numOld (tsRecoveredErrors pers1))
        then undo
        else return (Just x)

-- exists only for debugging
tiRecoveringFromErrorxx :: TI a -> TI a -> TI a
tiRecoveringFromErrorxx do_something _ = do_something

twarn :: WMsg -> TI ()
twarn w = lift (modify (addWarning w))
  where addWarning w s = s { tsWarns = w:(tsWarns s) }

-- Record that a symbol from a package was used
recordPackageUse :: Maybe Id -> TI ()
recordPackageUse Nothing = return ()  -- no package to record
recordPackageUse (Just pkg) = lift (modify (addPackage pkg))
  where addPackage pkg s = s { tsUsedPackages = S.insert pkg (tsUsedPackages s) }

recordATFResult :: Id -> [Type] -> Type -> TI ()
recordATFResult atfId args result =
    lift (modify addATF)
  where addATF s = s { tsATFCache = M.insert (atfId, args) result (tsATFCache s) }

recordATFUnpublished :: Id -> [Type] -> TI ()
recordATFUnpublished atfId args =
    lift (modify addKey)
  where addKey s = s { tsATFUnpublished = S.insert (atfId, args) (tsATFUnpublished s) }

-- XXX maybe someday get rid of this function and replace with catchError
handle :: TI a -> (EMsgs -> TI a) -> TI a
handle = catchError

getAllowIncoherent :: TI Bool
getAllowIncoherent = lift (gets tsAllowIncoherent)

-- temporarily turn off allowIncoherent
-- used for reducePredsAggressive (and possibly other things)
maskAllowIncoherent :: TI a -> TI a
maskAllowIncoherent m = do
  s_p <- lift get
  let old_ai = tsAllowIncoherent s_p
  lift $ put $ s_p  { tsAllowIncoherent = False }
  result <- m
  s_p' <- lift get
  lift $ put $ s_p' { tsAllowIncoherent = old_ai }
  return result

getFlags :: TI Flags
getFlags = lift (gets tsFlags)

setFlags :: Flags -> TI ()
setFlags new_flags = do
  let updFn s = s { tsFlags = new_flags }
  lift (modify updFn)

getSymTab :: TI SymTab
getSymTab = lift (gets tsSymTab)

getSubst :: TI Subst
getSubst = gets tsCurSubst

transSubst :: (Subst -> Subst) -> TStateRecover -> TStateRecover
transSubst f s = s { tsCurSubst = f (tsCurSubst s) }

updSubst :: (Subst -> Subst) -> TI ()
updSubst f = modify (transSubst f)

getBoundTVs :: TI [TyVar]
getBoundTVs = gets tsBoundTyVarStack >>= (return . concat)

-- get just the most recently bound tvars
getTopBoundTVs :: TI [TyVar]
getTopBoundTVs = gets tsBoundTyVarStack >>= (return . headOrErr "getTopBoundTVs")

addBoundTVs :: [TyVar] -> TI ()
addBoundTVs is = modify addVars
  where addVars s = s { tsBoundTyVarStack = is:(tsBoundTyVarStack s) }

popBoundTVs :: TI ()
popBoundTVs = modify dropVars
  where dropVars s = s { tsBoundTyVarStack = tail (tsBoundTyVarStack s) }

getExplPreds :: TI [EPred]
getExplPreds = gets tsExplPreds >>= (return . concat)

getTopExplPreds :: TI [EPred]
getTopExplPreds = gets tsExplPreds >>= (return . headOrErr "getTopExplPreds")

getTopEqScope :: TI EqScope
getTopEqScope = do
    scopes <- gets tsEqScopes
    return $ case scopes of
               (sc : _) -> sc
               []       -> emptyEqScope

getParentEqScope :: TI EqScope
getParentEqScope = do
    scopes <- gets tsEqScopes
    return $ case scopes of
               (_ : parent : _) -> parent
               _                -> emptyEqScope

setTopEqScope :: EqScope -> TI ()
setTopEqScope sc = modify upd
  where upd s = case tsEqScopes s of
                  (_ : rest) -> s { tsEqScopes = sc : rest }
                  []         -> internalError "TIMonad.setTopEqScope: empty tsEqScopes"

getEqSubst :: TI EqCanon
getEqSubst = es_canon <$> getTopEqScope

getParentEqSubst :: TI EqCanon
getParentEqSubst = es_canon <$> getParentEqScope

getEqMark :: TI (Maybe Int)
getEqMark = es_mark <$> getTopEqScope

getAllSolvingExplPreds :: TI [EPred]
getAllSolvingExplPreds = do
    sc <- getTopEqScope
    expls <- getExplPreds
    if es_has_local sc
      then return (apEqSub (es_canon sc) (expls ++ es_derived sc))
      else return expls

getExplPredsForTIExpl :: TI [EPred]
getExplPredsForTIExpl = do
    sc <- getTopEqScope
    if es_has_local sc
      then do
        expls <- getExplPreds
        return (apEqSub (es_canon sc) (expls ++ es_derived sc))
      else getTopExplPreds

hasActiveExplPreds :: TI Bool
hasActiveExplPreds = do
    expls <- gets tsExplPreds
    scopes <- gets tsEqScopes
    return (any (not . null) expls || any es_has_local scopes)

addExplPreds :: [EPred] -> TI ()
addExplPreds ps = modify addPreds
  where addPreds s =
            let inherited = case tsEqScopes s of
                              (top : _) -> top
                              []        -> emptyEqScope
            in  s { tsExplPreds = ps : tsExplPreds s
                  , tsEqScopes  = inherited : tsEqScopes s }

popExplPreds :: TI ()
popExplPreds = modify dropPreds
  where dropPreds s =
            let nextScopes = case tsEqScopes s of
                               (_ : rest) -> rest
                               [] -> internalError "TIMonad.popExplPreds: empty tsEqScopes"
            in  s { tsExplPreds = tailOrErr "TIMonad.popExplPreds" (tsExplPreds s)
                  , tsEqScopes  = nextScopes }

-- Evaluate an interface method's `when` guard outside the method's own
-- quantified type variables, explicit givens, and equality scope so neither
-- direct nor nested definitions in the guard can observe method-local evidence.
withParentExplFrame :: TI a -> TI a
withParentExplFrame act = do
    st0 <- get
    case (tsBoundTyVarStack st0, tsExplPreds st0, tsEqScopes st0) of
      (bTop : bRest, pTop : pRest, eTop : eRest) -> do
          put st0 { tsBoundTyVarStack = bRest
                  , tsExplPreds      = pRest
                  , tsEqScopes       = eRest }
          res <- act
          modify $ \st1 ->
              st1 { tsBoundTyVarStack = bTop : tsBoundTyVarStack st1
                  , tsExplPreds       = pTop : tsExplPreds st1
                  , tsEqScopes        = eTop : tsEqScopes st1 }
          return res
      _ -> act

getNumProven :: TI (S.Set Pred)
getNumProven = gets tsNumProven

getNumRefuted :: TI (S.Set Pred)
getNumRefuted = gets tsNumRefuted

addNumDecided :: [Pred] -> [Pred] -> TI ()
addNumDecided proven refuted = modify (\ s ->
    s { tsNumProven = S.union (S.fromList proven) (tsNumProven s),
        tsNumRefuted = S.union (S.fromList refuted) (tsNumRefuted s) })

mkEPred :: Pred -> TI EPred
mkEPred p = do i <- newDict
               return $ EPred (CVar i) p

clearSubst :: TI ()
clearSubst = modify (transSubst (const nullSubst))

extSubst :: String -> Subst -> TI ()
extSubst loc s' = do
  s <- getSubst
  when (doSubstTrace) $ do
    when (not (chkSubstOrder s' s)) $
      internalError(loc ++ " extSubst: " ++ ppReadable (s', s))
    traceM (loc ++ " extSubst: " ++ ppReadable s')
  when (doBoundCheck) $ do
    bvs <- getBoundTVs
    let bvSet = S.fromList bvs
        dom   = getSubstDomain s'
    case filter (`S.member` bvSet) dom of
      []  -> return ()
      bad -> internalError (loc ++ " extSubst: bound type variable(s) in " ++
                            "substitution domain: " ++ ppReadable (bad, s'))
    mMark <- getEqMark
    case mMark of
      Nothing -> return ()
      Just m ->
        case [ v | v <- dom, tv_num v >= 0 && tv_num v < m && S.notMember v bvSet ] of
          [] -> return ()
          bad -> internalError (loc ++ " extSubst: untouchable outer type variable(s) in " ++
                                "substitution domain: " ++ ppReadable (bad, m, s'))
  modify (transSubst (\s -> s' @@ s))

peekTyVarNum :: TI Int
peekTyVarNum = lift (gets tsNextTyVar)

getTyVarNum :: TI (Int)
getTyVarNum = lift $ do
  s <- get
  let n = tsNextTyVar s
  put (s { tsNextTyVar = n + 1 })
  return n

-- XXX consider adding tracing support for string in the name as with newVar
newTVar :: HasPosition a => String -> Kind -> a -> TI Type
newTVar msg k x = do
  let pos = getPosition x
  bvs <- getBoundTVs
  let loopVar = do
        n <- getTyVarNum
        let v = TyVar (enumId "tctyvar" pos n) n k
        if (v `elem` bvs) then loopVar
         else do
           when doVarTrace $ traceM ("newTVar: " ++ show n ++ " " ++ msg);
           return (TVar v)
  loopVar

-- convenience function for getting the TyVar
-- (when create a TVar for marking a place in the subst to trim back to)
newTVarId :: HasPosition a => String -> Kind -> a -> TI (TyVar, Type)
newTVarId msg k x = do
  tv <- newTVar msg k x
  case tv of
    TVar i -> return (i, tv)
    _ -> internalError (msg ++ ": call to newTVarId failed")

-- distinguish TyVars with generated names from those with user-given names
isNewTVar :: TyVar -> Bool
isNewTVar (TyVar i _ _) =
    -- new tvars are created with "enumId" which marks the Id as bad
    isBadId i

newDict :: TI Id
newDict = do
 n <- getTyVarNum
 when doVarTrace $ traceM ("newDict: " ++ ppReadable n)
 return (addIdProp (enumId "tcdict" noPosition n) IdPDict)

newVar :: Position -> String -> TI Id
newVar p str = do
    -- only make the name worse if tracing is on
    let varname = if doVarTrace then "tctemp_"++str++"_" else "tctemp"
    n <- getTyVarNum
    --traceM (ppReadable (p, n)) $
    return (enumId varname p n)

freshInst :: HasPosition a => String -> a -> Scheme -> TI (Qual Type, [Type])
freshInst msg x (Forall ks qt@(_ :=> t)) = do
    ts <- mapM (flip (newTVar ("freshInst " ++ msg)) x) ks
{-
    let ps :=> t = inst ts qt
        ps' = [ IsIn clsSize [t] | t <- ts, kind t == KNum ]
    return ((ps ++ ps') :=> t, ts)
-}
    return (inst ts qt, ts)

------

-- VPred is an unsolved predicate (at least in satisfy, satMany, sat...)
data VPred = VPred Id PredWithPositions
    deriving (Show)

instance Types VPred where
    apSub s (VPred i p) = VPred i (apSub s p)
    tv (VPred _ p) = tv p

instance PPrint VPred where
-- note that the colon (:) that gets printed here is NOT a list cons!
    pPrint d p (VPred i q) = pparen (p>0) (ppId d i <> text":" <> pPrint d 10 q)

getVPredPositions :: VPred -> [Position]
getVPredPositions (VPred i p) = getPredPositions p

-- the best position for a VPred should be its dictionary binding
instance HasPosition VPred where
  getPosition (VPred i p) = getPosition i


expandSynVPred :: VPred -> VPred
expandSynVPred (VPred i (PredWithPositions (IsIn c ts) poss anc)) = VPred i pwp'
  where pwp' = PredWithPositions p' poss anc
        p'   = IsIn c ts'
        ts'  = map expandSyn ts

-- the CExpr is a dictionary
data EPred = EPred CExpr Pred

instance Types EPred where
    apSub s (EPred e p) = EPred e (apSub s p)
    tv (EPred _ p) = tv p

instance PPrint EPred where
    pPrint d p (EPred e q) = pparen (p>0) (pparen True (pPrint d 0 e) <> text":" <> pPrint d 10 q)

type Infer2 e t r = [Assump] -> e -> TI ([VPred], t, r)

type CheckT e = [Assump] -> Type -> e -> TI ([VPred], e)
type TaskCheckT = [Assump] -> Type -> CExpr -> [CExpr] -> TI ([VPred], CExpr)

------

errorAtId :: (String -> ErrMsg) -> Id -> TI a
errorAtId econ i =
    let emsg = (getIdPosition i, econ (pfpString i))
    in  err emsg

findCons :: Type -> Id -> TI (Assump, Id)
findCons ct i = do
    (a, ti, _) <- findConsInfo ct i
    return (a, ti)

findConsInfo :: Type -> Id -> TI (Assump, Id, Maybe [Int])
findConsInfo ct i = do
    -- traceM ("findCons: " ++ show (ct,i))
    r <- getSymTab
    case findConVis r i of
     Just [ConInfo { ci_id = ti, ci_assump = a, ci_pkg = pkg, ci_vta_perm = mPerm }] -> do
        recordPackageUse pkg
        return (updAssumpPos i a, ti, mPerm)
     Just cs -> do
        s <- getSubst
        let ct' = apSub s ct
        case leftCon (expandSyn ct') of
         Nothing -> errorAtId (EConstrAmb (pfpString ct')) i
         Just di -> case [ (a, pkg, mPerm) | ConInfo {ci_id = i', ci_assump = a, ci_pkg = pkg, ci_vta_perm = mPerm} <- cs, qualEq di i'] of
                   [(a, pkg, mPerm)] -> do
                       recordPackageUse pkg
                       return (updAssumpPos i a, di, mPerm)
                   []  -> errSuggest r i
                   _   -> internalError "findCons ambig"
     Nothing -> errSuggest r i
  where
    errSuggest :: SymTab -> Id -> TI (Assump, Id, Maybe [Int])
    errSuggest r i =
      let mSuggest = case findType r i of
            Just (TypeInfo _ KNum _ _ _) -> Just "valueOf"
            Just (TypeInfo _ KStr _ _ _) -> Just "stringOf"
            _ -> Nothing
      in err (getIdPosition i, EUnboundCon (pfpString i) mSuggest)

findTyCon :: Id -> TI TyCon
findTyCon i = do
    r <- getSymTab
    case findType r i of
     Just (TypeInfo (Just i') k _ ts@(TItype _ t) pkg) -> do
        recordPackageUse pkg
        -- It's a type alias.  If the left element of the alias is a
        -- constructor, find the type of that constructor; otherwise,
        -- give up and return the info that's available.
        case (leftCon t) of
            Just aliased_i -> findTyCon aliased_i
            Nothing -> return (TyCon i' (Just k) ts)
     Just (TypeInfo (Just i') k _ ts pkg) -> do
        recordPackageUse pkg
        return (TyCon i' (Just k) ts)
     Just (TypeInfo Nothing _ _ _ _) ->
        internalError ("findTyCon: unexpected numeric or string type: " ++ ppReadable i)
     Nothing -> errorAtId EUnboundTyCon i

findCls :: CTypeclass -> TI Class
findCls i = do
    r <- getSymTab
    case findSClass r i of
     Just cl -> do
        recordPackageUse (pkg_src cl)
        return cl
     Nothing -> errorAtId EUnboundTyCon (typeclassId i)

bitCls :: TI Class
bitCls = findCls (CTypeclass idBits)

literalCls :: TI Class
literalCls = findCls (CTypeclass idLiteral)

realLiteralCls :: TI Class
realLiteralCls = findCls (CTypeclass idRealLiteral)

sizedLiteralCls :: TI Class
sizedLiteralCls = findCls (CTypeclass idSizedLiteral)

stringLiteralCls :: TI Class
stringLiteralCls = findCls (CTypeclass idStringLiteral)

numEqCls :: TI Class
numEqCls = findCls (CTypeclass idNumEq)

-- Given a field "field_id" encountered in the program (as a field select,
-- a field update, a field definition in a struct literal, or a pattern)
-- and the type "struct_ty" for the struct from the context (possibly just
-- a variable if we don't know anything yet),
-- Returns the type information for that field, if it is able to identify
-- a single field by that name which matches that type.
-- If we know the struct type, then we start with that information.  If
-- the type is only visible internally and is not visible to the user
-- (because it was not imported) or if the fields of the type were not
-- exported with the type, then we want to report those errors first
-- (to maintain the abstraction); if the type does not have a field by
-- that name, then we report that.  Otherwise, if there is not enough
-- type information, we report an error if no field by that name exists,
-- or if multiple fields by that name exist.  If one field by that name
-- is found, then we assume the struct type is that type, and the user
-- will get a mismatch error later if not.
--
findFields :: Type -> Id -> TI (Assump, Id, Int)
findFields struct_ty0 field_id = do
    --traceM("findFields: " ++ ppReadable (struct_ty, field_id))
    symt <- getSymTab

    -- Figure out what we know about the struct type
    -- Return values:
    --    Nothing = Type is not concrete
    --    Just (qtc, isImp, isVis, Nothing)
    --            = Type is not a struct
    --    Just (qtc, isImp, isVis, Just fs)
    --            = Type is a struct
    -- where
    --    qtc   = qualified type name
    --    isImp = whether the data type was imported by the user
    --    isVis = whether the internals of the type were exported
    --    fs    = struct fields
    --
    -- internally generated code is allowed to refer to invisible fields
    let ext = not (isInternal field_id)
              -- XXX some internal code is qualified but not marked
              -- XXX so for now allow this (Bug 1858)
              && isUnqualId field_id
        mayBeEvName = "_ev" `isPrefixOf` getIdBaseString field_id
        isHiddenEvField qtc =
            case findType symt qtc of
              Just (TypeInfo _ _ _ (TIstruct (SDataCon _ _ (Just n)) qfs) _) ->
                  any (\qf -> unQualId qf == unQualId field_id) (take n qfs)
              _ -> False
    let getTInfo t =
            case (leftTyCon (expandSyn t)) of
              Nothing -> Nothing
              Just (TyNum n _) -> Just (mkNumId n, True, True, Nothing)
              Just (TyStr s _) -> Just (mkStrId s, True, True, Nothing)
              Just (TyCon tc _ _) ->
                  case (findType symt tc) of
                    Just (TypeInfo (Just qtc) _ _ tcsort _)
                      -> let -- XXX would it be better to compute "isImp"
                             -- XXX by extracting the qualifier and looking
                             -- XXX in the import list?
                             isImp = case (findType symt (unQualId tc)) of
                                       Nothing -> False
                                       Just _  -> True
                             (isVis, tisort_info) = getSortInfo qtc tcsort
                         in  Just (qtc, isImp, isVis, tisort_info)
                    -- We expect it to be a value type
                    -- and we expect that the type has already been checked
                    _ -> internalError ("getTInfo: " ++ ppReadable tc)
        getSortInfo qtc tcsort@(TItype {}) =
            -- this should have been expanded
            internalError ("getSortInfo: " ++ ppReadable tcsort)
        getSortInfo qtc TIabstract =
            -- this should only occur for primitives
            (True, Nothing)
        getSortInfo qtc (TIatf {}) =
            -- ATF type constructors are not structs; expansion should have
            -- removed them, but if the type is still polymorphic treat as
            -- non-struct so the caller can report a proper type error
            (True, Nothing)
        getSortInfo qtc (TIdata [] _) =
            -- XXX we can't tell if its fields are visible
            (True, Nothing)
        getSortInfo qtc (TIdata (c:_) _) =
            case (findCon symt c) of
              Nothing -> internalError ("getSortInfo findCon: " ++
                                        ppReadable (qtc, c))
              Just cis ->
                  case [ (i, v) | (ConInfo { ci_id = i,
                                             ci_visible = v }) <- cis,
                                   i == qtc ] of
                    [(_, v)] -> (v, Nothing)
                    _ -> internalError ("getSortInfo findCon2: " ++
                                        ppReadable (qtc, c, cis))
        getSortInfo qtc (TIstruct _ []) =
            -- XXX we can't tell if its fields are visible
            (True, Just [])
        getSortInfo qtc (TIstruct _ fs@(f:_)) =
            case (findField symt f) of
              Nothing -> internalError ("getSortInfo findField: " ++
                                        ppReadable (qtc, f))
              Just fis ->
                  case [ (i, v) | (FieldInfo { fi_id = i,
                                               fi_visible = v }) <- fis,
                                   i == qtc ] of
                    [(_, v)] -> (v, Just fs)
                    _ -> internalError ("getSortInfo findField2: " ++
                                        ppReadable (qtc, f, fis))

    s <- getSubst
    let struct_ty = apSub s struct_ty0

    -- now report the error or the info
    case (getTInfo struct_ty) of
      Just (qtc, False, _, _) | ext ->
          err (getIdPosition field_id,
               EFieldsNotImp (pfpString qtc) (getIdQualString qtc))
      Just (qtc, _, False, _) | ext ->
          err (getIdPosition field_id, EFieldsNotVis (pfpString qtc))
      Just (qtc, _, _, Nothing) ->
          -- report the full type, not just the left constructor
          errorAtId (ENotStruct (pfpString struct_ty)) field_id
      Just (qtc, _, _, Just _) ->
          -- an evidence field of a payload struct is not a field for the user
          if ext && mayBeEvName && isHiddenEvField qtc
          then errorAtId (ENotField (pfpString qtc)) field_id
          else
            case (findField symt field_id) of
              Nothing -> errorAtId (ENotField (pfpString qtc)) field_id
              Just fs ->
                  case [ (i, a, n, pkg) | (FieldInfo { fi_id = i,
                                                        fi_arity = n,
                                                        fi_assump = a,
                                                        fi_pkg = pkg }) <- fs,
                                          i == qtc ] of
                    [(_, a, n, pkg)] -> do
                        recordPackageUse pkg
                        return (updAssumpPos field_id a, qtc, n)
                    [] -> errorAtId (ENotField (pfpString qtc)) field_id
                    xs -> internalError ("findFields ambig: " ++
                                         ppReadable (struct_ty, field_id, xs))
      Nothing ->
          -- not a concrete type, so we have no type to go on
          case (if ext then findFieldVis else findField) symt field_id of
            Nothing ->
                -- there are no structs with this field
                errorAtId EUnboundField field_id
            Just fs0 ->
                let fs = if ext && mayBeEvName
                         then filter (not . isHiddenEvField . fi_id) fs0
                         else fs0
                in  case fs of
                      [] -> errorAtId EUnboundField field_id
                      [FieldInfo {fi_id = qtc, fi_arity = n, fi_assump = a, fi_pkg = pkg }] -> do
                          -- there is only one struct with this field
                          -- if the expression is not that type, the user will get a
                          -- mismatch error later
                          recordPackageUse pkg
                          return (updAssumpPos field_id a, qtc, n)
                      _ ->
                          let tis = map (pfpString . fi_id) fs
                          in  errorAtId (EFieldAmb tis) field_id

updAssumpPos :: Id -> Assump -> Assump
updAssumpPos i (i' :>: s) = setIdPosition (getIdPosition i) i' :>: s


incrementSatStack :: TSSatElement -> TI ()
incrementSatStack x = do
  superstack <- gets tsSatStack
  let oldstack = sizedStackPeek superstack
  flags <- getFlags
  case (sizedStackPush (maxTIStackDepth flags) oldstack x) of
    Nothing -> (err(noPosition,ETypeStackOverflow))
    Just newstack ->
        modify (\ts -> ts { tsSatStack =
                              sizedStackModify superstack (const newstack)})

decrementSatStack :: TI ()
decrementSatStack = do
  superstack <- gets tsSatStack
  modify (\ts -> ts { tsSatStack =
                        sizedStackModify superstack sizedStackPop })

getSatStack :: TI [EPred]
getSatStack = do
  superstack <- gets tsSatStack
  case (sizedStackPeek superstack) of
    (SizedStack _ l) -> return l

pushSatStackContext :: TI ()
pushSatStackContext = do
  superstack <- gets tsSatStack
  flags <- getFlags
  case (sizedStackPush (maxTIStackDepth flags) superstack (mkSizedStack [])) of
    Nothing -> err (noPosition, ETypeSuperStackOverflow)
    Just newstack ->
        modify (\ts -> ts { tsSatStack = newstack })

popSatStackContext :: TI ()
popSatStackContext = do
  superstack <- gets tsSatStack
  modify (\ts -> ts { tsSatStack = (sizedStackPop superstack) })


-- CStruct and CPstruct can be used for either structs fields or
-- constructor fields, and it is up to the typechecker to decide
-- which is intended.
-- Given:
--   * Possible clue from the syntax (True for struct)
--   * Return-type expected by context
--   * Id of the type/constructor
--   * Ids of the fields
-- Returns either Left (for typecheck as struct) or Right (for constr).
--   * Left TyCon  = struct and its type constructor
--   * Right Id    = constructor and the name of its struct arg type
--
disambiguateStruct :: Maybe Bool -> Type -> Id -> [Id] ->
                      TI (Either TyCon Id)
disambiguateStruct mb td c is =
    case mb of
      Just True -> maybeFindTyCon c >>= handleStruct
      Just False -> findCons td c >>= \ (_ :>: sc, ti) -> handleCons (Right (sc, ti))
      Nothing -> do
        -- Determine if there is a constructor by this name
        mcons <- maybeFindCons c
        -- Determine if there is a type by this name
        mtype <- maybeFindTyCon c
        -- Attempt to disambiguate
        case (mcons, mtype) of
          (Nothing, _)        -> handleStruct mtype
          (Just mti, Nothing) -> handleCons mti
          (Just (Left _), Just _) ->
            -- XXX we could do more checking, or possibly warn?
            handleStruct mtype
          (Just (Right (sc, ti)), Just _) -> do
            -- Confirm that the constructor has an SDataCon argument with named fields
            arg_is_cons <- isSDataConNamedM (conPayloadId sc ti c)
            if arg_is_cons
              then -- XXX further check that some of the names match?
                   handleCons (Right (sc, ti))
              else handleStruct mtype
 where
   conPayloadId (Forall _ (_ :=> conTy)) dataId conId =
      case fst (getArrows conTy) of
        [argTy] | Just (TyCon pid _ (TIstruct (SDataCon {}) _)) <- leftTyCon argTy -> pid
        _ -> mkTCId dataId conId

   -- Whether a constructor with this name and expected return type exists,
   -- and then either its scheme+type or ambiguity errors (if multiple exist)
   maybeFindCons :: Id -> TI (Maybe (Either [EMsg] (Scheme, Id)))
   maybeFindCons i =
      let isEConstrAmb (_, EConstrAmb _ _) = True
          isEConstrAmb _ = False
          err_handler es = if all isEConstrAmb (errmsgs es)
                           then return $ Just (Left (errmsgs es))
                           else return $ Nothing
      in  (findCons td i >>= \ (_ :>: sc, ti) -> return (Just (Right (sc, ti)))) `handle` err_handler

   maybeFindTyCon i =
      (findTyCon i >>= \ tyc -> return (Just tyc)) `handle` \ _ -> return Nothing

   isSDataConNamedM i = do
      mcons <- maybeFindTyCon i
      case mcons of
          Just (TyCon _ _ (TIstruct (SDataCon _ True _) _))
            -> return True
          _ -> return False

   isSDataConBSVTaggedM i = do
      mcons <- maybeFindTyCon i
      case mcons of
          Just (TyCon _ _ (TIstruct (SDataCon _ named mEv) _))
            -> return (case mEv of Just _ -> True; Nothing -> named)
          _ -> return False

   handleCons (Left es) = errs "tiExpr CStruct" es
   handleCons (Right (sc, ti)) = do
      let payloadId = conPayloadId sc ti c
      -- Confirm that the constructor has an SDataCon argument with named fields,
      -- or a refining `data ... where` payload struct when accessed via BSV `tagged K { ... }`.
      arg_is_cons <- if mb == Just False
                       then isSDataConBSVTaggedM payloadId
                       else isSDataConNamedM payloadId
      if arg_is_cons
        then return (Right payloadId)
        else err (getPosition c, EConstrFieldsNotNamed (pfpString c) (pfpString ti))

   handleStruct (Just tyc@(TyCon c' (Just k) (TIstruct ss qfs))) =
      return (Left tyc)
   handleStruct (Just (TyCon _ _ _)) =
      err (getPosition c, ENotStructId (pfpString c))
   handleStruct _ =
      -- This is the same message that findTyCon would report
      err (getPosition c, EUnboundTyCon (pfpString c))
