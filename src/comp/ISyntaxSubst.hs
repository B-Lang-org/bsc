{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE FunctionalDependencies #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE CPP #-}
#if MIN_VERSION_GLASGOW_HASKELL(9,1,0,0)
#else
{-
This is needed for ghc 8.8.4 on Ubuntu 22.04 LTS, or else `type
ExprSubstCtx ctx a = SubstContext ctx (IExpr a)` triggers

* Non type-variable argument
    in the constraint: SubstContext ctx (IExpr a)
  (Use FlexibleContexts to permit this)
-}
{-# LANGUAGE FlexibleContexts #-}
#endif

module ISyntaxSubst(
        -- Public API
        tSubst,
        eSubst,
        etSubst,
        tSubstBatch,
        eSubstBatch,
        eSubstClosed,
        eScanClosed,
        eSubstClosedT,
        tSubstClosedT,
        forceTypeCtx,
        tSubstScan,
        tyEffectFree,
        -- Internal types (exposed for testing/debugging)
        SubstContext(..),
        SomeCtx(..),
        EmptyExpr(..),
        SingleExpr(..),
        BatchExpr(..),
        EmptyType(..),
        SingleType(..),
        BatchType(..),
        ExprSubstCtx,
        TypeSubstCtx
) where

import ISyntax
import Changed
import Id
import CType(TISort(..))
import PreIds(idTStrCat, idTNumToStr)
import qualified Data.Set as S
import qualified Data.Map as M

-- ============================================================
-- Substitution contexts

-- Existential wrapper for when context type changes
data SomeCtx v where
  SomeCtx :: SubstContext ctx v => ctx -> SomeCtx v

-- Type family for batch context types
type family BatchCtx v where
  BatchCtx (IExpr a) = BatchExpr a
  BatchCtx IType = BatchTypeNorm

-- Typeclass for substitution contexts (unified for IExpr and IType)
class SubstContext ctx v | ctx -> v where
  lookupVar :: Id -> ctx -> Maybe v
  ctxIsEmpty :: ctx -> Bool
  ctxContainsVar :: Id -> ctx -> Bool
  ctxRemove :: Id -> ctx -> SomeCtx v
  ctxAdd :: Id -> v -> ctx -> BatchCtx v
  ctxNorm :: ctx -> v -> Changed v
  -- True if no variable in the given free-variable set is in the
  -- substitution domain, i.e. substituting under a tree with these
  -- free variables cannot change it.  Only type contexts answer
  -- precisely; expression contexts conservatively say False.
  -- Asked at every interior type node: an instance must not scan its
  -- whole domain when the set is the smaller of the two.
  ctxAvoids :: VarSet -> ctx -> Bool

-- Constraint synonyms for clarity
type ExprSubstCtx ctx a = SubstContext ctx (IExpr a)
type TypeSubstCtx ctx = SubstContext ctx IType

-- ============================================================
-- Expression substitution contexts

-- Empty context (size 0)
data EmptyExpr a = EmptyExpr

instance SubstContext (EmptyExpr a) (IExpr a) where
  lookupVar _ _ = Nothing
  ctxIsEmpty _ = True
  ctxContainsVar _ _ = False
  ctxRemove _ _ = SomeCtx (EmptyExpr :: EmptyExpr a)
  ctxAdd _ _ _ = error "ctxAdd on EmptyExpr: impossible (no free vars to cause alpha-conversion)"
  ctxNorm _ _ = Unchanged
  ctxAvoids _ _ = True

-- Single substitution (size 1) - uses direct equality, no Map
data SingleExpr a = SingleExpr !Id !(IExpr a) !(S.Set Id)

instance SubstContext (SingleExpr a) (IExpr a) where
  lookupVar i' (SingleExpr i x _) = if i == i' then Just x else Nothing
  ctxIsEmpty _ = False
  ctxContainsVar i' (SingleExpr _ _ fvs) = i' `S.member` fvs
  ctxRemove i' s@(SingleExpr i _ _) =
    if i == i' then SomeCtx (EmptyExpr :: EmptyExpr a) else SomeCtx s
  ctxAdd i' x' (SingleExpr i x fvs) =
    BatchExpr (M.fromList [(i,x), (i',x')]) (fvs `S.union` fVars x')
  ctxNorm _ _ = Unchanged
  ctxAvoids _ _ = False

-- Batch substitution (size >= 2) - uses Map
data BatchExpr a = BatchExpr !(M.Map Id (IExpr a)) !(S.Set Id)

instance SubstContext (BatchExpr a) (IExpr a) where
  lookupVar i (BatchExpr m _) = M.lookup i m
  ctxIsEmpty _ = False  -- BatchExpr always has size >= 2
  ctxContainsVar i (BatchExpr _ fvs) = i `S.member` fvs
  ctxRemove i (BatchExpr m fvs) =
    let m' = M.delete i m
    in case M.size m' of
         0 -> SomeCtx (EmptyExpr :: EmptyExpr a)
         1 -> let (j, x) = M.findMin m'
              in SomeCtx $ SingleExpr j x fvs
         _ -> SomeCtx $ BatchExpr m' fvs
  ctxAdd i x (BatchExpr m fvs) =
    BatchExpr (M.insert i x m) (fvs `S.union` fVars x)
  ctxNorm _ _ = Unchanged
  ctxAvoids _ _ = False

-- ============================================================
-- Type substitution contexts

-- Empty type context
data EmptyType = EmptyType

instance SubstContext EmptyType IType where
  lookupVar _ _ = Nothing
  ctxIsEmpty _ = True
  ctxContainsVar _ _ = False
  ctxRemove _ _ = SomeCtx EmptyType
  ctxAdd _ _ _ = error "ctxAdd on EmptyType: impossible (no free vars to cause alpha-conversion)"
  ctxNorm _ _ = Unchanged
  ctxAvoids _ _ = True

-- Single type substitution
data SingleType = SingleType !Id !IType !VarSet

instance SubstContext SingleType IType where
  lookupVar i' (SingleType i t _) = if i == i' then Just t else Nothing
  ctxIsEmpty _ = False
  ctxContainsVar i' (SingleType _ _ fvs) = i' `vsMember` fvs
  ctxRemove i' s@(SingleType i _ _) =
    if i == i' then SomeCtx EmptyType else SomeCtx s
  ctxAdd i' t' (SingleType i t fvs) =
    BatchTypeNorm (M.fromList [(i,t), (i',t')]) (fvs `vsUnion` fTVarSet t') (\ _ -> Unchanged)
  ctxNorm _ _ = Unchanged
  ctxAvoids fvs (SingleType i _ _) = not (i `vsMember` fvs)

-- Single type substitution with normalization
data SingleTypeNorm = SingleTypeNorm !Id !IType !VarSet !(IType -> Changed IType)

instance SubstContext SingleTypeNorm IType where
  lookupVar i' (SingleTypeNorm i t _ _) = if i == i' then Just t else Nothing
  ctxIsEmpty _ = False
  ctxContainsVar i' (SingleTypeNorm _ _ fvs _) = i' `vsMember` fvs
  ctxRemove i' s@(SingleTypeNorm i _ _ _) =
    if i == i' then SomeCtx EmptyType else SomeCtx s
  ctxAdd i' t' (SingleTypeNorm i t fvs norm) =
    BatchTypeNorm (M.fromList [(i,t), (i',t')]) (fvs `vsUnion` fTVarSet t') norm
  ctxNorm (SingleTypeNorm _ _ _ norm) = norm
  ctxAvoids fvs (SingleTypeNorm i _ _ _) = not (i `vsMember` fvs)

-- Batch type substitution
data BatchType = BatchType !(M.Map Id IType) !VarSet

instance SubstContext BatchType IType where
  lookupVar i (BatchType m _) = M.lookup i m
  ctxIsEmpty _ = False
  ctxContainsVar i (BatchType _ fvs) = i `vsMember` fvs
  ctxRemove i (BatchType m fvs) =
    let m' = M.delete i m
    in case M.size m' of
         0 -> SomeCtx EmptyType
         1 -> let (j, t) = M.findMin m'
              in SomeCtx $ SingleType j t fvs
         _ -> SomeCtx $ BatchType m' fvs
  ctxAdd i t (BatchType m fvs) =
    BatchTypeNorm (M.insert i t m) (fvs `vsUnion` fTVarSet t) (\ _ -> Unchanged)
  ctxNorm _ _ = Unchanged
  ctxAvoids fvs (BatchType m _) = avoidsKeys fvs m

-- Batch type substitution with normalization
data BatchTypeNorm = BatchTypeNorm !(M.Map Id IType) !VarSet !(IType -> Changed IType)

instance SubstContext BatchTypeNorm IType where
  lookupVar i (BatchTypeNorm m _ _) = M.lookup i m
  ctxIsEmpty _ = False
  ctxContainsVar i (BatchTypeNorm _ fvs _) = i `vsMember` fvs
  ctxRemove i (BatchTypeNorm m fvs norm) =
    let m' = M.delete i m
    in case M.size m' of
         0 -> SomeCtx EmptyType
         1 -> let (j, t) = M.findMin m'
              in SomeCtx $ SingleTypeNorm j t fvs norm
         _ -> SomeCtx $ BatchTypeNorm m' fvs norm
  ctxAdd i t (BatchTypeNorm m fvs norm) =
    BatchTypeNorm (M.insert i t m) (fvs `vsUnion` fTVarSet t) norm
  ctxNorm (BatchTypeNorm _ _ norm) = norm
  ctxAvoids fvs (BatchTypeNorm m _ _) = avoidsKeys fvs m

-- True if no variable of the set is a key of the map.  Walks the smaller
-- of the two and looks its members up in the other, so one answer costs
-- at most the smaller size in lookups: none for a ground subtree, the
-- number of free variables where those are few, and the size of the
-- substitution below a node with many.
avoidsKeys :: VarSet -> M.Map Id IType -> Bool
avoidsKeys fvs m
  | S.size fvs <= M.size m = not (any (`M.member` m) fvs)
  | otherwise = M.foldrWithKey (\ k _ r -> not (k `vsMember` fvs) && r) True m

-- ============================================================
-- Type substitution

-- Internal type substitution with context
{-# SPECIALIZE tSubstWith :: EmptyType -> S.Set Id -> IType -> Changed IType #-}
{-# SPECIALIZE tSubstWith :: SingleType -> S.Set Id -> IType -> Changed IType #-}
{-# SPECIALIZE tSubstWith :: BatchType -> S.Set Id -> IType -> Changed IType #-}
{-# SPECIALIZE tSubstWith :: BatchTypeNorm -> S.Set Id -> IType -> Changed IType #-}
tSubstWith :: TypeSubstCtx tctx => tctx -> S.Set Id -> IType -> Changed IType
tSubstWith tctx allIds t
    | ctxIsEmpty tctx = Unchanged
    | otherwise = sub tctx allIds t
  where
    -- sub needs to be polymorphic because the context type can change at
    -- ctxAdd (to batch) or ctxRemove (to single or empty)
    sub :: TypeSubstCtx tctx' => tctx' -> S.Set Id -> IType -> Changed IType
    -- Pruning: if a subtree's cached free variables are disjoint from
    -- the substitution domain, no variable under it is replaced; skip
    -- it.  The full walk does one more thing there: it renames every
    -- quantifier whose binder is free in the substitution payloads,
    -- even when the body contains no domain variable.  A skipped
    -- subtree keeps those binder names, so the result is
    -- alpha-equivalent to the full walk, not always identical.  The
    -- ITForAll case also checks ctxContainsVar, which keeps the rename
    -- of a quantifier that is itself the node visited (fewer names
    -- differ from the full walk; quantifiers below a skipped node
    -- still keep theirs).
    -- The pruning guards are gated on the flag itself, never on the
    -- cached sets: with the cache disabled the fields hold dummy empty
    -- sets, which would otherwise prune everything.
    sub tctx allIds tt@(ITForAll i k t)
      | ftvCacheEnabled, ctxAvoids (fTVarSet tt) tctx,
        not (ctxContainsVar i tctx) =
          Unchanged
    sub tctx allIds tt@(ITForAll i k t) =
      case lookupVar i tctx of
        Just _ ->
          -- Variable shadowed: remove from context and continue
          -- We reprocess tt because it is possible i is in the free vars
          -- of the context, so we will need alpha-conversion.
          -- We call tSubstWith so that we check if the context is now empty.
          case ctxRemove i tctx of
            SomeCtx tctx' -> tSubstWith tctx' allIds tt
        Nothing ->
          if ctxContainsVar i tctx
          then -- Alpha-conversion needed: add renaming and continue
            let !i'     = cloneId (S.toList allIds) i
                tctx'   = ctxAdd i (ITVar i') tctx
                allIds' = S.insert i' allIds
            in Changed $ ITForAll i' k $ changedOr t (sub tctx' allIds' t)
          else -- No conflict: continue with same context
            changed1 (ITForAll i k) (sub tctx allIds t)
    sub tctx allIds tt@(ITAp f a)
      | ftvCacheEnabled, ctxAvoids (fTVarSet tt) tctx = Unchanged
      | otherwise =
          changed2 ITAp f a (sub tctx allIds f) (sub tctx allIds a)
    sub tctx _      tt@(ITVar i) = maybe Unchanged Changed (lookupVar i tctx)
    sub _    _      tt@(ITCon _ _ _) = Unchanged
    sub _    _      tt@(ITNum _) = Unchanged
    sub _    _      tt@(ITStr _) = Unchanged

-- Public API: single type substitution
{-# INLINE tSubst #-}
tSubst :: Id -> IType -> IType -> IType
tSubst i t ty = changedOr ty (tSubstWith (SingleType i t (fTVarSet t)) (fTVars t `S.union` aTVars ty) ty)

-- Public API: batch type substitution
{-# INLINE tSubstBatch #-}
tSubstBatch :: M.Map Id IType -> IType -> IType
tSubstBatch typeMap t
  | M.null typeMap = t
  | M.size typeMap == 1 =
      let (i, ty) = M.findMin typeMap
      in tSubst i ty t
  | otherwise =
      let ftxv = foldr (vsUnion . fTVarSet) vsEmpty (M.elems typeMap)
          tctx = BatchType typeMap ftxv
          allIds = S.unions (map fTVars (M.elems typeMap)) `S.union` aTVars t
      in changedOr t (tSubstWith tctx allIds t)

-- ============================================================
-- Expression and type substitution

-- Helper: apply type and expression substitution to IConInfo.
-- tsubFn substitutes/normalizes types; esubFn substitutes expressions.
etSubstIConInfo :: (IType -> Changed IType) -> (IExpr a -> Changed (IExpr a))
                -> IConInfo a -> Changed (IConInfo a)
-- ICVerilog: substitute iConType and each type in vMethTs
etSubstIConInfo tsubFn _ ii@(ICVerilog { }) =
  changed2 (\t vts -> ii { iConType = t, vMethTs = vts })
           (iConType ii) (vMethTs ii)
           (tsubFn (iConType ii)) (mapChanged (mapChanged tsubFn) (vMethTs ii))
-- ICType: iConType is always itType (no free variables), only substitute iType
etSubstIConInfo tsubFn _ ii@(ICType { }) =
  changed1 (\t' -> ii { iType = t' }) (tsubFn (iType ii))
-- ICUndet: substitute iConType and recurse into optional expression
etSubstIConInfo tsubFn esubFn ii@(ICUndet { imVal = mval }) =
  changed2 (\ct mv -> ii { iConType = ct, imVal = mv })
           (iConType ii) mval
           (tsubFn (iConType ii)) (mapMaybeChanged esubFn mval)
-- ICClock: recurse into clock wires (iConType is always Bit 1, no substitution needed)
etSubstIConInfo _tsubFn esubFn ii@(ICClock { iClock = clk }) =
  changed1 (\clk' -> ii { iClock = clk' }) (subClk esubFn clk)
-- ICReset: recurse into reset wires (iConType is always Bit 1, no substitution needed)
etSubstIConInfo _tsubFn esubFn ii@(ICReset { iReset = rst }) =
  changed1 (\rst' -> ii { iReset = rst' }) (subRst esubFn rst)
-- ICInout: substitute iConType and recurse into inout (clock + reset + wire)
etSubstIConInfo tsubFn esubFn ii@(ICInout { iInout = io }) =
  changed2 (\ct io' -> ii { iConType = ct, iInout = io' })
           (iConType ii) io
           (tsubFn (iConType ii)) (subIo esubFn io)
-- ICLazyArray: substitute iConType and recurse into uninit expressions
-- (the array pointer itself is left alone)
etSubstIConInfo tsubFn esubFn ii@(ICLazyArray { uninit = mu }) =
  changed2 (\ct mu' -> ii { iConType = ct, uninit = mu' })
           (iConType ii) mu
           (tsubFn (iConType ii)) (mapMaybeChanged (subPair esubFn) mu)
-- ICDef: top-level definition; don't follow recursive references
etSubstIConInfo _ _ ii@(ICDef { }) = Unchanged
-- ICValue: evaluator-created definition; too late to substitute
etSubstIConInfo _ _ ii@(ICValue { }) = Unchanged
-- Catch-all: substitute iConType only
-- We do not have special handling for ICStateVar because we do not enter the
-- IStateVar it contains. This is because we don't want the IStateVars in ICStateVars
-- and the IStateVars store in the evaluator's monad to become inconsistent.
etSubstIConInfo tsubFn _ ii =
  changed1 (\t' -> ii { iConType = t' }) (tsubFn (iConType ii))

-- Helpers for recursing into clock/reset/inout structures
subClk :: (IExpr a -> Changed (IExpr a)) -> IClock a -> Changed (IClock a)
subClk esubFn clk =
  changed1 (\w -> clk { ic_wires = w }) (esubFn (ic_wires clk))

subRst :: (IExpr a -> Changed (IExpr a)) -> IReset a -> Changed (IReset a)
subRst esubFn rst =
  changed2 (\c w -> rst { ir_clock = c, ir_wire = w })
           (ir_clock rst) (ir_wire rst)
           (subClk esubFn (ir_clock rst)) (esubFn (ir_wire rst))

subIo :: (IExpr a -> Changed (IExpr a)) -> IInout a -> Changed (IInout a)
subIo esubFn io =
  changed3 (\c r w -> io { io_clock = c, io_reset = r, io_wire = w })
           (io_clock io) (io_reset io) (io_wire io)
           (subClk esubFn (io_clock io)) (subRst esubFn (io_reset io))
           (esubFn (io_wire io))

subPair :: (IExpr a -> Changed (IExpr a)) -> (IExpr a, IExpr a)
        -> Changed (IExpr a, IExpr a)
subPair esubFn (a, b) = changed2 (,) a b (esubFn a) (esubFn b)

-- Internal expression substitution with contexts
{-# SPECIALIZE eSubstWith :: EmptyExpr a -> EmptyType -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: SingleExpr a -> EmptyType -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: EmptyExpr a -> SingleType -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: SingleExpr a -> SingleType -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: EmptyExpr a -> SingleTypeNorm -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: SingleExpr a -> SingleTypeNorm -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: BatchExpr a -> EmptyType -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: EmptyExpr a -> BatchType -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: SingleExpr a -> BatchType -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: EmptyExpr a -> BatchTypeNorm -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: SingleExpr a -> BatchTypeNorm -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: BatchExpr a -> SingleType -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: BatchExpr a -> BatchType -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
{-# SPECIALIZE eSubstWith :: BatchExpr a -> BatchTypeNorm -> S.Set Id -> IExpr a -> Changed (IExpr a) #-}
eSubstWith :: (ExprSubstCtx ectx a, TypeSubstCtx tctx)
           => ectx -> tctx -> S.Set Id -> IExpr a -> Changed (IExpr a)
eSubstWith ectx tctx allIds e
    | ctxIsEmpty ectx && ctxIsEmpty tctx = Unchanged
    | otherwise = sub ectx tctx allIds e
  where
    tSubWithNorm :: (TypeSubstCtx tctx') => tctx' -> S.Set Id -> IType -> Changed IType
    tSubWithNorm tctx allIds t =
      -- Need to normalize the entire type after substitution, because even if the original type is in normal form,
      -- we may substitute into a type function application that can now be reduced.
      changed1 (changedOrId $ ctxNorm tctx) $ tSubstWith tctx allIds t
    -- sub needs to be polymorphic because the context type can change at
    -- ctxAdd (to batch) or ctxRemove (to single or empty) for both contexts
    sub :: (ExprSubstCtx ectx' a, TypeSubstCtx tctx') => ectx' -> tctx' -> S.Set Id -> IExpr a -> Changed (IExpr a)
    sub ectx tctx allIds ee@(ILam i t e) =
      case lookupVar i ectx of
        Just _ ->
          -- Variable shadowed: remove from context and continue
          -- We reprocess ee because it is possible i is in the free vars
          -- of the context, so we will need alpha-conversion.
          -- We call eSubstWith so that we check if the context is now empty.
          case ctxRemove i ectx of
            SomeCtx ectx' -> eSubstWith ectx' tctx allIds ee
        Nothing ->
          if ctxContainsVar i ectx
          then -- Alpha-conversion needed: add renaming and continue
            let !i'     = cloneId (S.toList allIds) i
                ectx'   = ctxAdd i (IVar i') ectx
                allIds' = S.insert i' allIds
                !t'     = changedOr t (tSubWithNorm tctx allIds' t)
                !e'     = changedOr e (sub ectx' tctx allIds' e)
            in Changed $ ILam i' t' e'
          else -- No conflict: continue with same contexts
            changed2 (ILam i) t e (tSubWithNorm tctx allIds t) (sub ectx tctx allIds e)
    sub ectx tctx allIds ee@(ILAM i k e) =
      case lookupVar i tctx of
        Just _ ->
          -- Variable shadowed: remove from context and continue
          -- We reprocess ee because it is possible i is in the free vars
          -- of the context, so we will need alpha-conversion.
          -- We call eSubstWith so that we check if both contexts are now empty.
          case ctxRemove i tctx of
            SomeCtx tctx' -> eSubstWith ectx tctx' allIds ee
        Nothing ->
          if ctxContainsVar i tctx
          then -- Alpha-conversion needed: add renaming and continue
            let !i'     = cloneId (S.toList allIds) i
                tctx'   = ctxAdd i (ITVar i') tctx
                allIds' = S.insert i' allIds
                !e'     = changedOr e (sub ectx tctx' allIds' e)
            in Changed $ ILAM i' k e'
          else -- No conflict: continue with same contexts
            changed1 (ILAM i k) (sub ectx tctx allIds e)
    sub ectx _    _      ee@(IVar i) = maybe Unchanged Changed (lookupVar i ectx)
    sub ectx tctx allIds ee@(IAps f ts es) =
        changed3 IAps f ts es (sub ectx tctx allIds f) (mapChanged (tSubWithNorm tctx allIds) ts) (mapChanged (sub ectx tctx allIds) es)
    -- Use helper for IConInfo (handles both type and expression substitution)
    sub ectx tctx allIds ee@(ICon i ii) =
        changed1 (ICon i) (etSubstIConInfo (tSubWithNorm tctx allIds)
                                           (sub ectx tctx allIds) ii)
    sub _    _    _      ee@(IRefT _ _ _ _) = Unchanged  -- no free tyvar inside IRef

-- Public API: single expression substitution
{-# INLINE eSubst #-}
eSubst :: Id -> IExpr a -> IExpr a -> IExpr a
eSubst i x e
    | Changed e' <- result = e'
    | otherwise = e
  where fvx = fVars x
        allIds = fvx `S.union` aVars e
        result = eSubstWith (SingleExpr i x fvx) EmptyType allIds e

-- Public API: type substitution in expression
{-# INLINE etSubst #-}
etSubst :: forall a. Id -> IType -> IExpr a -> IExpr a
etSubst i t e
    | Changed e' <- result = e'
    | otherwise = e
  where allIds = fTVars t `S.union` aVars e
        result = eSubstWith (EmptyExpr :: EmptyExpr a) (SingleType i t (fTVarSet t)) allIds e

-- Public API: batch expression and type substitution, with normalization
{-# INLINE eSubstBatch #-}
eSubstBatch :: forall a. (IType -> Changed IType) -> M.Map Id (IExpr a) -> M.Map Id IType -> IExpr a -> IExpr a
eSubstBatch norm exprMap typeMap e
    | exprSize == 0 && typeSize == 0 = e
    | Changed e' <- result = e'
    | otherwise = e
  where
    exprSize = M.size exprMap
    typeSize = M.size typeMap
    result = case (exprSize, typeSize) of
          (0, 1) -> let (i, t) = M.findMin typeMap
                    in eSubstWith (EmptyExpr :: EmptyExpr a) (SingleTypeNorm i t (fTVarSet t) norm) (fTVars t `S.union` aVars e) e
          (0, _) -> let ftxv = foldr (vsUnion . fTVarSet) vsEmpty (M.elems typeMap)
                        ftx = S.unions (map fTVars (M.elems typeMap))
                    in eSubstWith (EmptyExpr :: EmptyExpr a) (BatchTypeNorm typeMap ftxv norm) (ftx `S.union` aVars e) e
          (1, 0) -> let (i, x) = M.findMin exprMap
                        fvx = fVars x
                    in eSubstWith (SingleExpr i x fvx) EmptyType (fvx `S.union` aVars e) e
          (1, 1) -> let (ei, ex) = M.findMin exprMap
                        (ti, tt) = M.findMin typeMap
                        fvx = fVars ex
                    in eSubstWith (SingleExpr ei ex fvx) (SingleTypeNorm ti tt (fTVarSet tt) norm) (fvx `S.union` fTVars tt `S.union` aVars e) e
          (1, _) -> let (ei, ex) = M.findMin exprMap
                        fvx = fVars ex
                        ftxv = foldr (vsUnion . fTVarSet) vsEmpty (M.elems typeMap)
                        ftx = S.unions (map fTVars (M.elems typeMap))
                    in eSubstWith (SingleExpr ei ex fvx) (BatchTypeNorm typeMap ftxv norm) (fvx `S.union` ftx `S.union` aVars e) e
          (_, 0) -> let fvx = S.unions $ M.elems $ M.map fVars exprMap
                    in eSubstWith (BatchExpr exprMap fvx) EmptyType (fvx `S.union` aVars e) e
          (_, 1) -> let fvx = S.unions $ M.elems $ M.map fVars exprMap
                        (ti, tt) = M.findMin typeMap
                    in eSubstWith (BatchExpr exprMap fvx) (SingleTypeNorm ti tt (fTVarSet tt) norm) (fvx `S.union` fTVars tt `S.union` aVars e) e
          (_, _) -> let fvx = S.unions $ M.elems $ M.map fVars exprMap
                        ftxv = foldr (vsUnion . fTVarSet) vsEmpty (M.elems typeMap)
                        ftx = S.unions (map fTVars (M.elems typeMap))
                    in eSubstWith (BatchExpr exprMap fvx) (BatchTypeNorm typeMap ftxv norm) (fvx `S.union` ftx `S.union` aVars e) e

-- Public API: batch expression substitution whose payloads are all closed.
-- The same result as eSubstBatch with no type substitution, without the
-- O(size of map) free-variable union per call: with closed payloads that
-- union is empty, so no binder needs renaming.
eSubstClosed :: forall a. M.Map Id (IExpr a) -> IExpr a -> IExpr a
eSubstClosed exprMap e
    | M.null exprMap = e
    | M.size exprMap == 1
    , let (i, x) = M.findMin exprMap =
        changedOr e (eSubstWith (SingleExpr i x S.empty) EmptyType S.empty e)
    | otherwise =
        changedOr e (eSubstWith (BatchExpr exprMap S.empty) EmptyType S.empty e)

-- What eSubstClosed's walk forces, in its order, without building: each
-- node it visits, the list cells of type and argument lists, the Ids it looks
-- up, and the parts of an IConInfo that etSubstIConInfo enters.  No type is
-- forced (the type context is empty).  The payloads must be forced already
-- (as the free-variable union forces them); a lookup then forces only the
-- Id, so a variable needs no lookup.  False if a binder empties the
-- context, which stops the walk below it; True if the walk reaches every
-- node.
eScanClosed :: M.Map Id (IExpr a) -> IExpr a -> Bool
eScanClosed m0 e0
    | M.null m0 = False
    | otherwise = goE m0 e0
  where
    both :: Bool -> Bool -> Bool
    both !r1 !r2 = r1 && r2
    forceList :: [b] -> ()
    forceList [] = ()
    forceList (_:xs) = forceList xs
    forceList2 :: [[b]] -> ()
    forceList2 [] = ()
    forceList2 (x:xs) = case forceList x of () -> forceList2 xs
    goE !m e = case e of
      ILam i _ b -> case M.lookup i m of
                      Just _ -> let m' = M.delete i m
                                in if M.null m' then False else goE m' b
                      Nothing -> goE m b
      ILAM _ _ b -> goE m b
      IVar i -> i `seq` True
      IAps f ts es -> case goE m f of
                        r1 -> r1 `seq` case forceList ts of
                                         () -> both r1 (goEs m es)
      ICon _ ii -> goI m ii
      IRefT _ _ _ _ -> True
    goEs !_ [] = True
    goEs !m (x:xs) = case goE m x of
                       r -> r `seq` both r (goEs m xs)
    goClk !m clk = goE m (ic_wires clk)
    goRst !m rst = case goClk m (ir_clock rst) of
                     r -> r `seq` both r (goE m (ir_wire rst))
    -- the cases of etSubstIConInfo
    goI !m ii = case ii of
      ICVerilog { } -> case forceList2 (vMethTs ii) of () -> True
      ICUndet { imVal = mval } -> maybe True (goE m) mval
      ICClock { iClock = clk } -> goClk m clk
      ICReset { iReset = rst } -> goRst m rst
      ICInout { iInout = io } ->
        case goClk m (io_clock io) of
          r1 -> r1 `seq` case goRst m (io_reset io) of
                           r2 -> r2 `seq` both (r1 && r2) (goE m (io_wire io))
      ICLazyArray { uninit = mu } ->
        case mu of
          Nothing -> True
          Just (a, b) -> case goE m a of
                           r -> r `seq` both r (goE m b)
      -- the other constants hold no expression that etSubstIConInfo enters
      _ -> True

-- Public API: batch substitution whose expression payloads are closed and
-- whose type payloads are ground, normalizing changed types as eSubstBatch
-- does.  No binder can need renaming, so the free-variable unions and the
-- avoid set are empty.
eSubstClosedT :: forall a. (IType -> Changed IType) -> M.Map Id (IExpr a)
              -> M.Map Id IType -> IExpr a -> IExpr a
eSubstClosedT norm exprMap typeMap e
    | M.null typeMap = eSubstClosed exprMap e
    | M.null exprMap = changedOr e (eSubstWith (EmptyExpr :: EmptyExpr a) tctx S.empty e)
    | M.size exprMap == 1
    , let (i, x) = M.findMin exprMap =
        changedOr e (eSubstWith (SingleExpr i x S.empty) tctx S.empty e)
    | otherwise = changedOr e (eSubstWith (BatchExpr exprMap S.empty) tctx S.empty e)
  where tctx = BatchTypeNorm typeMap vsEmpty norm

-- A binder type under eSubstClosedT's type context, as its walk rewrites it
-- (normalized only when the substitution changed it).
tSubstClosedT :: (IType -> Changed IType) -> M.Map Id IType -> IType -> IType
tSubstClosedT norm typeMap t
    | M.null typeMap = t
    | otherwise = changedOr t (changed1 (changedOrId norm)
                                (tSubstWith (BatchTypeNorm typeMap vsEmpty norm) S.empty t))

-- What building eSubstBatch's type context forces: its payloads and their
-- free-variable sets, in the same order.
forceTypeCtx :: M.Map Id IType -> ()
forceTypeCtx typeMap
    | M.size typeMap == 1 = let (_, t) = M.findMin typeMap
                            in t `seq` fTVarSet t `seq` ()
    | otherwise = foldr (vsUnion . fTVarSet) vsEmpty (M.elems typeMap) `seq` ()

-- The walk eSubstWith makes over an expression under a type context with
-- domain dom and ground payloads, without building anything: the same
-- nodes in the same order.  f2 stands for building the type context, which
-- the walk does at the first point it consults it.  -1 when some type the
-- walk changes may have an effect beyond building type nodes (see
-- tyEffectFree), or when a binder empties the type context (the walk then
-- depends on the expression context); otherwise 1 if the walk consults the
-- type context and 0 if not.
tSubstScan :: () -> S.Set Id -> IExpr a -> Int
tSubstScan f2 dom0 e0 = goE 0 dom0 e0
  where
    andThen :: Int -> (Int -> Int) -> Int
    andThen r k = if r < 0 then r else k r
    {-# INLINE andThen #-}
    goE !st !dom e = case e of
      ILam _ t b -> goT st dom t `andThen` \st' -> goE st' dom b
      ILAM i _ b
        | i `S.member` dom -> f2 `seq` let !dom' = S.delete i dom
                                       in if S.null dom' then -1 else goE 1 dom' b
        | otherwise -> f2 `seq` goE 1 dom b
      IVar _ -> st
      IAps f ts es -> goE st dom f `andThen` \s1 -> goTs s1 dom ts `andThen` \s2 -> goEs s2 dom es
      ICon _ ii -> goI st dom ii
      IRefT _ _ _ _ -> st
    goEs !st _ [] = st
    goEs !st dom (x:xs) = goE st dom x `andThen` \st' -> goEs st' dom xs
    goTs !st _ [] = st
    goTs !st dom (x:xs) = goT st dom x `andThen` \st' -> goTs st' dom xs
    goTss !st _ [] = st
    goTss !st dom (ts:tss) = goTs st dom ts `andThen` \st' -> goTss st' dom tss
    goT !st dom t = case t of
      ITForAll _ _ _ -> f2 `seq` interior
      ITAp _ _ -> f2 `seq` interior
      ITVar _ -> f2 `seq` 1
      _ -> st
      where interior | S.disjoint (fTVarSet t) dom = 1
                     | tyEffectFree t = 1
                     | otherwise = -1
    goM _ !st _ Nothing = st
    goM g !st dom (Just x) = g st dom x
    goPair !st dom (a, b) = goE st dom a `andThen` \st' -> goE st' dom b
    goClk !st dom clk = goE st dom (ic_wires clk)
    goRst !st dom rst = goClk st dom (ir_clock rst) `andThen` \st' -> goE st' dom (ir_wire rst)
    goIo !st dom io = goClk st dom (io_clock io) `andThen` \s1 ->
                      goRst s1 dom (io_reset io) `andThen` \s2 -> goE s2 dom (io_wire io)
    -- the cases of etSubstIConInfo
    goI !st dom ii = case ii of
      ICVerilog { } -> goT st dom (iConType ii) `andThen` \st' -> goTss st' dom (vMethTs ii)
      ICType { } -> goT st dom (iType ii)
      ICUndet { imVal = mval } -> goT st dom (iConType ii) `andThen` \st' -> goM goE st' dom mval
      ICClock { iClock = clk } -> goClk st dom clk
      ICReset { iReset = rst } -> goRst st dom rst
      ICInout { iInout = io } -> goT st dom (iConType ii) `andThen` \st' -> goIo st' dom io
      ICLazyArray { uninit = mu } -> goT st dom (iConType ii) `andThen` \st' -> goM goPair st' dom mu
      ICDef { } -> st
      ICValue { } -> st
      _ -> goT st dom (iConType ii)

-- No head whose application or normalization can intern a string or
-- consult the type-function cache: building an application of a string
-- operator interns its result, and normalizing an associated type function
-- looks it up in a cache that grows during evaluation.  Numeric operators
-- reduce to numerals and are harmless.
tyEffectFree :: IType -> Bool
tyEffectFree (ITAp f a) = tyEffectFree f && tyEffectFree a
tyEffectFree (ITForAll _ _ b) = tyEffectFree b
tyEffectFree (ITCon i _ s) = case s of
                               TIatf { } -> False
                               _ -> i /= idTStrCat && i /= idTNumToStr
tyEffectFree _ = True

{-# INLINE mapChanged #-}
mapChanged :: (a -> Changed a) -> [a] -> Changed [a]
mapChanged _ [] = Unchanged
mapChanged f xs0@(x:xs) = changed2 (:) x xs (f x) (mapChanged f xs)
