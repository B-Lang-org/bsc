{-# LANGUAGE BangPatterns #-}
-- Common code used by various converters

module AExpr2Util(
  getMethodOutputPorts,
  getSingleMethodOutputPort,
  getMethodOutputPortAt,
  SatOps(..),
  satSymWidth,
  holdsASAny,
  satTrySymCmp,
  satTryClampIf,
  satTryClampedAnd
) where

import Control.Applicative ((<|>))
import Control.Monad (guard, foldM)
import Data.Bits (shiftL)
import qualified Data.Map as M
import Data.List(find, genericIndex)

import ErrorUtil(internalError)
import PPrint
import Id(qualEq)
import IntLit(IntLit(..))
import Prim(PrimOp(..))
import ASyntax
import ASyntaxUtil(aSize, aExprSubExprs)
import VModInfo(VModInfo(..), VFieldInfo(..), vName_to_id)


-- -------------------------

-- Different methods on submodules might be defined to use the same ports,
-- so two AMethCall expressions might differ but be logically equivalent.
-- If we declare separate variables for the two calls, then the solver will
-- not recognize that they are equal.  Rather than assert all of the
-- equivalences in the solver's context, we can reduce each AMethCall to a
-- canonical form before declaring a variable.  The canonical form is defined
-- to be the same for two AMethCalls that are logically equivalent.

-- This canonicalization needs to happen for any expression with arguments
-- that is being replaced with a variable, because method calls might appear
-- in the arguments.

-- XXX For SMT solvers, instead of replacing foreign expressions with a variable,
-- XXX we can replace them with an unevaluated function applied to its arguments!
-- XXX That way, the SMT solver will handle any equivalence of the arguments.

getMethodOutputPorts :: (M.Map AId VModInfo) -> AId -> AId -> [AId]
getMethodOutputPorts stateMap modId methId =
  let mod_err = internalError("canonMethCalls: module not found: " ++
                              ppReadable modId)
      fields = vFields $ M.findWithDefault mod_err modId stateMap
      meth_err = internalError("canonMethCalls: method not found: " ++
                               ppReadable (modId, methId))
      findFn (Method { vf_name = i }) = qualEq i methId
      findFn _ = False
      ports = case (find findFn fields) of
                Just (Method { vf_outputs = os }) -> os
                _ -> meth_err
      out_err = internalError("canonMethCalls: method has no output: " ++
                              ppReadable (modId, methId))
  in  if null ports then out_err else map (vName_to_id . fst) ports

-- A bare method reference (with no tuple selection) refers to a method with a
-- single output port.  Return that (canonical) port, failing if the method has
-- multiple output ports (those must be reached through a tuple selector).
getSingleMethodOutputPort :: (M.Map AId VModInfo) -> AId -> AId -> AId
getSingleMethodOutputPort stateMap modId methId =
  case getMethodOutputPorts stateMap modId methId of
    [portId] -> portId
    ports -> internalError ("getSingleMethodOutputPort: unexpected output ports: " ++
                            ppReadable (modId, methId, ports))

-- The output port at the given tuple-selector index, for a method whose result
-- is split across multiple output ports.  ATupleSel indices are 1-based (AConv
-- builds them as idx + 1), while getMethodOutputPorts is a 0-based list, so
-- shift by one to index it.
getMethodOutputPortAt :: (M.Map AId VModInfo) -> AId -> AId -> Integer -> AId
getMethodOutputPortAt stateMap modId methId selIdx =
  getMethodOutputPorts stateMap modId methId `genericIndex` (selIdx - 1)

-- -------------------------
-- Sound 32-bit bitvector abstraction for symbolic-width comparisons and
-- clamped dynamic array indices (shared by Yices and STP).
--
-- Every symbolic-width Bit#(w) atom is mapped to a shared 32-bit BV variable
-- `bv32(x)`.  For any concrete width assignment (all w >= 0) and any true
-- satisfying assignment `alpha`, values `< 2^20` map identically and the
-- finitely many distinct values `>= 2^20` embed order-isomorphically into
-- `[2^20, 2^32 - 1]`.  Constants `v` are only matched against a zero-extended
-- expression `ext(x)` whose concrete leading-zero prefix `k_z` guarantees
-- `0 <= v < 2^(min k_z 20)` so `v` cannot truncate at any width `w >= 0`.
--
-- Two matches are taken as one value only when they are the same expression
-- and that expression holds no ASAny: an ASAny is an independent value at
-- each place where it occurs (see the ASAny case of the converters).

satSymWidth :: Integer
satSymWidth = 32

maxSatClampBits :: Integer
maxSatClampBits = 20

boundForPrefix :: Integer -> Integer
boundForPrefix kz = 1 `shiftL` fromInteger (min (max 0 kz) maxSatClampBits)

peelSatDef :: M.Map AId ADef -> Int -> AExpr -> AExpr
peelSatDef _ 0 e = e
peelSatDef dmap d e@(ASDef _ i) =
    maybe e (peelSatDef dmap (d - 1) . adef_expr) (M.lookup i dmap)
peelSatDef _ _ e = e

canonSymAtom :: M.Map AId VModInfo -> M.Map AId ADef -> AExpr -> AExpr
canonSymAtom smap dmap e0 = case peelSatDef dmap 8 e0 of
    AMethCall ty modId methId args ->
        AMethCall ty modId (getSingleMethodOutputPort smap modId methId) args
    AMethValue ty modId methId ->
        AMethValue ty modId (getSingleMethodOutputPort smap modId methId)
    ATupleSel ty (AMethCall _ modId methId args) selIdx ->
        AMethCall ty modId (getMethodOutputPortAt smap modId methId selIdx) args
    ATupleSel ty (AMethValue _ modId methId) selIdx ->
        AMethValue ty modId (getMethodOutputPortAt smap modId methId selIdx)
    e -> e

holdsASAny :: AExpr -> Bool
holdsASAny (ASAny {}) = True
holdsASAny e          = any holdsASAny (aExprSubExprs e)

sameSymAtom :: AExpr -> AExpr -> Bool
sameSymAtom x1 x2 = x1 == x2 && not (holdsASAny x1)

isZeroLit :: AExpr -> Bool
isZeroLit (ASInt _ _ (IntLit { ilValue = 0 })) = True
isZeroLit _                                    = False

isSymBitExpr :: AExpr -> Bool
isSymBitExpr e = case ae_type e of { ATBit sz -> not (isConcreteSize sz); _ -> False }

-- Peel zero-extension wrappers (PrimZeroExt or PrimConcat with leading 0
-- literals) down to an underlying symbolic-width Bit expression, returning
-- `(atom, k_z)` where `k_z >= 0` is the concrete leading-zero bit count.
peelZeroExt :: M.Map AId VModInfo -> M.Map AId ADef -> Int -> AExpr -> Maybe (AExpr, Integer)
peelZeroExt smap dmap = go 0
  where
    go !kz d e0 =
        let e1 = peelSatDef dmap 8 e0
            peeled
              | d <= 0 = Nothing
              | APrim _ (ATBit resSz) PrimZeroExt [x] <- e1 =
                  let dz = case aSizeSub resSz (aSize x) of
                             SizeConst z | z > 0 -> z
                             _                   -> 0
                  in  go (kz + dz) (d - 1) x
              | APrim _ _ PrimConcat es@(_:_:_) <- e1
              , (zs, [x]) <- span isZeroLit es
              , not (null zs) =
                  let dz = sum [ w | ASInt _ (ATBit (SizeConst w)) _ <- zs ]
                  in  go (kz + dz) (d - 1) x
              | otherwise = Nothing
        in  peeled <|> (guard (isSymBitExpr e1) >> Just (canonSymAtom smap dmap e1, kz))

-- Match `ext <= hi`, `ext < hi + 1`, or `ext == 0` where `ext` is a
-- zero-extended (or direct) symbolic-width Bit expression and `hi` fits in
-- the concrete leading-zero prefix (so `hi` never truncates for any w >= 0).
matchSymUpperBound :: M.Map AId VModInfo -> M.Map AId ADef -> AExpr -> Maybe (AExpr, Integer)
matchSymUpperBound smap dmap e0 =
    -- `lit` is the literal of the comparison (it has to fit in the zero
    -- prefix itself) and `h` is the upper bound that the comparison gives
    let ret src lit h = do
            (x, kz) <- peelZeroExt smap dmap 4 src
            guard (h >= 0 && lit < boundForPrefix kz)
            Just (x, h)
    in  case peelSatDef dmap 8 e0 of
          APrim _ _ PrimULE [src, ASInt _ _ (IntLit { ilValue = hi })]  -> ret src hi hi
          APrim _ _ PrimULT [src, ASInt _ _ (IntLit { ilValue = hi1 })] -> ret src hi1 (hi1 - 1)
          APrim _ _ PrimEQ  [src, z] | isZeroLit z                      -> ret src 0 0
          APrim _ _ PrimEQ  [z, src] | isZeroLit z                      -> ret src 0 0
          _ -> Nothing

-- Match a low-bit extract `ext[w-1:0]` (or zero-padded low extract / trunc)
-- from a zero-extended or direct symbolic-width Bit expression.
matchSymLowExtract :: M.Map AId VModInfo -> M.Map AId ADef -> AExpr -> Maybe (AExpr, Integer)
matchSymLowExtract smap dmap e0 =
    case peelSatDef dmap 8 e0 of
      APrim _ _ PrimExtract [src, ASInt _ _ (IntLit { ilValue = hiB }), z]
        | isZeroLit z && hiB >= 0 && hiB < maxSatClampBits ->
            (\(x, _) -> (x, hiB + 1)) <$> peelZeroExt smap dmap 4 src
      APrim _ (ATBit (SizeConst w)) PrimTrunc [src]
        | w >= 1 && w <= maxSatClampBits ->
            (\(x, _) -> (x, w)) <$> peelZeroExt smap dmap 4 src
      APrim _ _ PrimConcat es@(_:_:_)
        | [rest] <- dropWhile isZeroLit es -> matchSymLowExtract smap dmap rest
      _ -> Nothing

matchSatClampIndex :: M.Map AId VModInfo -> M.Map AId ADef -> Integer -> [AExpr]
                   -> Maybe (AExpr, Integer, Integer, Integer)
matchSatClampIndex smap dmap k_sat [c, t, f] | k_sat >= 1 && k_sat <= maxSatClampBits = do
    ASInt _ _ (IntLit { ilValue = sent }) <- Just (peelSatDef dmap 8 f)
    (x1, hi)   <- matchSymUpperBound smap dmap c
    (x2, wLow) <- matchSymLowExtract smap dmap t
    guard (sameSymAtom x1 x2 && hi < (1 `shiftL` fromInteger k_sat) && hi < (1 `shiftL` fromInteger wLow))
    Just (x1, hi, sent, k_sat)
matchSatClampIndex _ _ _ _ = Nothing

flattenBAnd :: M.Map AId ADef -> Int -> [AExpr] -> [AExpr]
flattenBAnd _ 0 es = es
flattenBAnd dmap d es = concatMap go es
  where
    go e = case peelSatDef dmap 8 e of
             APrim _ _ PrimBAnd sub -> flattenBAnd dmap (d - 1) sub
             _                      -> [e]

-- A conjunct of an AND after matchSatClampedAnd
data ClampConj = ConjFalse             -- the whole AND cannot hold
               | ConjEq AExpr Integer  -- `x == v` on the 32-bit variable of x
               | ConjKeep AExpr        -- converted as it is

-- In an AND that holds an upper bound `ext(x) <= hi` on a symbolic-width
-- atom, a test of the low bits of the same atom, `low(x) == v` with
-- `hi < 2^wLow`, is a test of the whole value: it becomes `x == v`, and the
-- AND cannot hold when `v > hi`.  The bounds are collected in one pass and
-- each conjunct is looked up once, so the work is linear in the conjuncts
-- (times the map lookup).  Nothing when no conjunct is rewritten.
matchSatClampedAnd :: M.Map AId VModInfo -> M.Map AId ADef -> [AExpr] -> Maybe [ClampConj]
matchSatClampedAnd smap dmap args
    | M.null bounds      = Nothing
    | any isPaired conjs = Just conjs
    | otherwise          = Nothing
  where
    flatArgs = flattenBAnd dmap 4 args
    -- the tightest bound of each atom
    bounds = M.fromListWith min
                 [ (x, hi) | Just (x, hi) <- map (matchSymUpperBound smap dmap) flatArgs
                           , not (holdsASAny x) ]
    conjs = map pair flatArgs
    pair e = case matchLowEq e of
               Just (x, wLow, v)
                 | v >= 0
                 , Just hi <- M.lookup x bounds
                 , hi < (1 `shiftL` fromInteger wLow) ->
                     if v <= hi then ConjEq x v else ConjFalse
               _ -> ConjKeep e
    isPaired (ConjKeep _) = False
    isPaired _            = True
    matchLowEq e = case peelSatDef dmap 8 e of
      APrim _ _ PrimEQ [lhs, ASInt _ _ (IntLit { ilValue = v })] ->
          (\(x, w) -> (x, w, v)) <$> matchSymLowExtract smap dmap lhs
      APrim _ _ PrimEQ [ASInt _ _ (IntLit { ilValue = v }), rhs] ->
          (\(x, w) -> (x, w, v)) <$> matchSymLowExtract smap dmap rhs
      APrim _ _ PrimBNot [inner] -> do
          (x, w) <- matchSymLowExtract smap dmap inner
          guard (w == 1)
          Just (x, 1, 0)
      _ -> do
          (x, w) <- matchSymLowExtract smap dmap e
          guard (w == 1)
          Just (x, 1, 1)

data SatOps m expr ty = SatOps {
    soGetDefMap   :: m (M.Map AId ADef),
    soGetStateMap :: m (M.Map AId VModInfo),
    soConvSymAtom :: AExpr -> m expr,
    soConvBool    :: AExpr -> m expr,
    soMkBitsTy    :: Integer -> ty,
    soBoolTy      :: ty,
    soMkFalse     :: m expr,
    soMkBVConst   :: Integer -> Integer -> m expr,
    soMkEq        :: expr -> expr -> m expr,
    soMkBVLe      :: expr -> expr -> m expr,
    soMkBVLt      :: expr -> expr -> m expr,
    soMkBVExtract :: expr -> Int -> Int -> m expr,
    soMkIte       :: expr -> expr -> expr -> m expr,
    soMkAnd2      :: expr -> expr -> m expr
}

satTrySymCmp :: Monad m => SatOps m e t -> PrimOp -> [AExpr] -> m (Maybe (e, t))
satTrySymCmp ops op [a1, a2] | op `elem` [PrimEQ, PrimULE, PrimULT] = do
    dmap <- soGetDefMap ops
    smap <- soGetStateMap ops
    let cmp = case op of { PrimEQ -> soMkEq ops; PrimULE -> soMkBVLe ops; _ -> soMkBVLt ops }
        checkConst sw x y = do
            (orig, kz) <- peelZeroExt smap dmap 4 x
            ASInt _ _ (IntLit { ilValue = v }) <- Just (peelSatDef dmap 8 y)
            guard (v >= 0 && v < boundForPrefix kz)
            Just (orig, v, sw)
    case checkConst False a1 a2 <|> checkConst True a2 a1 of
      Just (orig, v, swapped) -> do
          yx <- soConvSymAtom ops orig
          yv <- soMkBVConst ops satSymWidth v
          yr <- if swapped && op /= PrimEQ then cmp yv yx else cmp yx yv
          return (Just (yr, soBoolTy ops))
      Nothing -> case (peelZeroExt smap dmap 4 a1, peelZeroExt smap dmap 4 a2) of
        (Just (x1, _), Just (x2, _)) -> do
            y1 <- soConvSymAtom ops x1
            y2 <- soConvSymAtom ops x2
            yr <- cmp y1 y2
            return (Just (yr, soBoolTy ops))
        _ -> return Nothing
satTrySymCmp _ _ _ = return Nothing

satTryClampIf :: Monad m => SatOps m e t -> Integer -> [AExpr] -> m (Maybe (e, t))
satTryClampIf ops k_sat args = do
    dmap <- soGetDefMap ops
    smap <- soGetStateMap ops
    case matchSatClampIndex smap dmap k_sat args of
      Nothing -> return Nothing
      Just (orig_x, hi, sentinel, _) -> do
          yx    <- soConvSymAtom ops orig_x
          yhi   <- soMkBVConst ops satSymWidth hi
          yc    <- soMkBVLe ops yx yhi
          ylow  <- soMkBVExtract ops yx 0 (fromInteger (k_sat - 1))
          ysent <- soMkBVConst ops k_sat sentinel
          yite  <- soMkIte ops yc ylow ysent
          return (Just (yite, soMkBitsTy ops k_sat))

satTryClampedAnd :: Monad m => SatOps m e t -> [AExpr] -> m (Maybe (e, t))
satTryClampedAnd ops args = do
    dmap <- soGetDefMap ops
    smap <- soGetStateMap ops
    let isFalse ConjFalse = True
        isFalse _         = False
        conv ConjFalse    = soMkFalse ops
        conv (ConjKeep e) = soConvBool ops e
        conv (ConjEq x v) = do
            yx <- soConvSymAtom ops x
            yv <- soMkBVConst ops satSymWidth v
            soMkEq ops yx yv
    case matchSatClampedAnd smap dmap args of
      Nothing -> return Nothing
      Just conjs
        | any isFalse conjs -> do
            yf <- soMkFalse ops
            return (Just (yf, soBoolTy ops))
        | otherwise -> do
            ys <- mapM conv conjs
            case ys of
              []       -> return Nothing
              (y:rest) -> do
                yres <- foldM (soMkAnd2 ops) y rest
                return (Just (yres, soBoolTy ops))

-- -------------------------

