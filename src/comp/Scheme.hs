{-# LANGUAGE CPP, PatternSynonyms #-}
module Scheme(
    Scheme(Forall, SchemeVis),
    scVisibleCount,
    visibleOwnCount,
    quantify,
    quantifyPrimitive,
    quantifyInOrder,
    quantifyInOrderWithVis,
    quantifyWithHeader,
    quantifyInferred,
    orderedFreeTyVarsType,
    provisoOrder,
    freeTyVarSet,
    toScheme
) where

#if defined(__GLASGOW_HASKELL__) && (__GLASGOW_HASKELL__ >= 804)
import Prelude hiding ((<>))
#endif

import qualified Data.List as List
import qualified Data.Map as M
import qualified Data.Set as S
import CType
import Type
import Subst
import Pred
import PFPrint
import Id(Id, getIdProvisoRank)
import Position(noPosition, HasPosition(..))
import Eval(NFData(..), rnf3)

-- A scheme is a (possibly qualified) type polymorphic over some type variables
-- referred to as TGen n (where n is the index in the [Kind] list).
-- The Int prefix count records how many leading binders are addressable by
-- visible type application; trailing compiler-synthesized binders are
-- instantiated implicitly.
data Scheme = SchemeVis !Int [Kind] (Qual Type)
              deriving (Show)

pattern Forall :: [Kind] -> Qual Type -> Scheme
pattern Forall ks qt <- SchemeVis _ ks qt
{-# COMPLETE Forall #-}

instance Eq Scheme where
    SchemeVis _ ks1 qt1 == SchemeVis _ ks2 qt2 = ks1 == ks2 && qt1 == qt2

scVisibleCount :: Scheme -> Int
scVisibleCount (SchemeVis vis _ _) = vis

visibleOwnCount :: Scheme -> Int -> [TyVar] -> Qual Type -> Int
visibleOwnCount sc nHdr ownVars qt =
    let visOwnCap = max 0 (scVisibleCount sc - nHdr)
        freeSet   = freeTyVarSet qt
    in  length [ v | v <- take visOwnCap ownVars, S.member v freeSet ]

instance PPrint Scheme where
  pPrint d p (Forall ks qt) = pparen (p>0) $
    foldr (\ (t,k) r -> text "/\\ (" <> pPrint d 0 t <+> text "::" <+> pPrint d 0 k <> text ") ." <+> r) (pPrint d 0 qt)
    (zip (map (TGen noPosition) [0..]) ks)

instance PVPrint Scheme where
  pvPrint d p (Forall ks qt) = pparen (p>0) $
    foldr (\ (t,k) r -> text "/\\ (" <> pPrint d 0 t <+> text "::" <+> pPrint d 0 k <> text ") ." <+> r) (pvPrint d 0 qt)
    (zip (map (TGen noPosition) [0..]) ks)

instance Types Scheme where
    apSub s (SchemeVis vis ks qt) = SchemeVis vis ks (apSub s qt)
    tv      (SchemeVis _ _ qt)    = tv qt

instance NFData Scheme where
    rnf (SchemeVis vis ks qt) = rnf3 vis ks qt

dedupVars :: S.Set TyVar -> [TyVar] -> (S.Set TyVar, [TyVar])
dedupVars seen0 vs0 =
    let step (seen, revAcc) v
          | S.member v seen = (seen, revAcc)
          | otherwise       = (S.insert v seen, v : revAcc)
        (seen1, revOut) = List.foldl' step (seen0, []) vs0
    in  (seen1, reverse revOut)

-- Turn a qualified type (qt) into a scheme over some type variables (vs)
-- using declaration-order quantification (with no enclosing header).
-- The reverse of quantify is inst (q.v.).
quantify :: [TyVar] -> Qual Type -> Scheme
quantify vs qt = snd (quantifyWithHeader [] vs qt)

-- Preserve legacy tv (ps :=> t) binder order for compiler Cprimitive
-- declarations whose PrimOp evaluators hardcode their type-argument positions.
quantifyPrimitive :: Qual Type -> Scheme
quantifyPrimitive qt =
    let vs  = tv qt
        vis = length (takeWhile (not . isSynthTyVar) vs)
        ks  = map kind vs
        s   = mkSubst (zipWith (\v n -> (v, TGen (getPosition v) n)) vs [0..])
    in  SchemeVis vis ks (apSub s qt)

-- Order the generalizable variables of qt deterministically:
--   1. explicit enclosing header variables (hdrIds), in declaration order
--   2. remaining non-synthetic variables in base type t (left-to-right)
--   3. remaining non-synthetic variables in provisos ps (left-to-right,
--      as the provisos were written: see provisoOrder)
--   4. remaining compiler-synthesized variables (t first, then ps)
-- Groups 1..3 form the visible type-application prefix (scVisibleCount).
quantifyWithHeader :: [Id] -> [TyVar] -> Qual Type -> ([TyVar], Scheme)
quantifyWithHeader hdrIds genPool qt@(ps :=> t) =
    (orderedVars, SchemeVis visCount ks (apSub s qt))
  where
    genSet   = S.fromList genPool
    baseVars = [ v | v <- orderedFreeTyVarsType t, S.member v genSet ]
    predVars = [ v | v <- provisoOrder (orderedFreeTyVarsPreds ps), S.member v genSet ]
    freeMap  = List.foldl' (\mp v -> M.insertWith (\_ old -> old) (getTyVarId v) v mp)
                      M.empty
                      (baseVars ++ predVars)
    hdrCandidates = [ v | hid <- hdrIds, Just v <- [M.lookup hid freeMap] ]
    (seen1, hdrGroup)   = dedupVars S.empty hdrCandidates
    (seen2, baseGroup)  = dedupVars seen1 [ v | v <- baseVars, not (isSynthTyVar v) ]
    (seen3, predGroup)  = dedupVars seen2 [ v | v <- predVars, not (isSynthTyVar v) ]
    (_,     synthGroup) = dedupVars seen3 ([ v | v <- baseVars, isSynthTyVar v ] ++
                                           [ v | v <- predVars, isSynthTyVar v ])
    visVars     = hdrGroup ++ baseGroup ++ predGroup
    visCount    = length visVars
    orderedVars = visVars ++ synthGroup
    ks          = map kind orderedVars
    s           = mkSubst (zipWith (\v n -> (v, TGen (getPosition v) n)) orderedVars [0..])

-- Quantify an implicitly-typed local binding over inferred variables (all of
-- which come from newTVar and remain visible), ordering base-type variables
-- before proviso-only variables.
quantifyInferred :: [TyVar] -> Qual Type -> ([TyVar], Scheme)
quantifyInferred genPool qt@(ps :=> t) =
    (orderedVars, SchemeVis (length orderedVars) ks (apSub s qt))
  where
    genSet      = S.fromList genPool
    baseVars    = [ v | v <- orderedFreeTyVarsType t, S.member v genSet ]
    predVars    = [ v | v <- orderedFreeTyVarsPreds ps, S.member v genSet ]
    orderedVars = snd (dedupVars S.empty (baseVars ++ predVars))
    ks          = map kind orderedVars
    s           = mkSubst (zipWith (\v n -> (v, TGen (getPosition v) n)) orderedVars [0..])

-- Quantify over the variables in vs that occur free in qt, preserving the
-- first-occurrence order of vs rather than reordering by tv qt.
quantifyInOrder :: [TyVar] -> Qual Type -> Scheme
quantifyInOrder vs qt =
    let freeSet = freeTyVarSet qt
        vs'     = snd (dedupVars S.empty [ v | v <- vs, S.member v freeSet ])
        vis     = length (takeWhile (not . isSynthTyVar) vs')
        ks      = map kind vs'
        s       = mkSubst (zipWith (\v n -> (v, TGen (getPosition v) n)) vs' [0..])
    in  SchemeVis vis ks (apSub s qt)

quantifyInOrderWithVis :: Int -> [TyVar] -> Qual Type -> Scheme
quantifyInOrderWithVis visCap vs qt =
    let freeSet = freeTyVarSet qt
        vs'     = snd (dedupVars S.empty [ v | v <- vs, S.member v freeSet ])
        vis     = max 0 (min visCap (length vs'))
        ks      = map kind vs'
        s       = mkSubst (zipWith (\v n -> (v, TGen (getPosition v) n)) vs' [0..])
    in  SchemeVis vis ks (apSub s qt)

collectOrderedTypeVars :: S.Set TyVar -> (S.Set TyVar, [TyVar]) -> Type -> (S.Set TyVar, [TyVar])
collectOrderedTypeVars masked st@(seen, acc) (TVar u)
  | S.member u masked || S.member u seen = st
  | otherwise = (S.insert u seen, u : acc)
collectOrderedTypeVars masked st (TAp l r) =
    collectOrderedTypeVars masked (collectOrderedTypeVars masked st l) r
collectOrderedTypeVars masked st (TForall bvs (CQType ps b)) =
    let masked' = List.foldl' (flip S.insert) masked bvs
        st1 = List.foldl' (\s (CPred _ ts) -> List.foldl' (collectOrderedTypeVars masked') s ts) st ps
    in  collectOrderedTypeVars masked' st1 b
collectOrderedTypeVars _ st _ = st

orderedFreeTyVarsType :: Type -> [TyVar]
orderedFreeTyVarsType ty0 =
    reverse (snd (collectOrderedTypeVars S.empty (S.empty, []) ty0))

orderedFreeTyVarsPreds :: [PredWithPositions] -> [TyVar]
orderedFreeTyVarsPreds ps =
    reverse (snd (List.foldl' stepPred (S.empty, []) ps))
  where
    stepPred st p =
        let IsIn _ args = removePredPositions p
        in  List.foldl' (collectOrderedTypeVars S.empty) st args

-- The provisos of a declared signature arrive context-reduced, in the order
-- in which the solver left them (as a rule the written order reversed, and
-- another order when a solved proviso changed one that was kept).  Context
-- reduction has recorded on each type variable its place among the provisos
-- as written; that place decides.  A variable without one (no declared
-- signature) keeps its place in the list, after those that have one.
provisoOrder :: [TyVar] -> [TyVar]
provisoOrder = List.sortBy (\ a b -> compare (rank a) (rank b))
  where rank :: TyVar -> Either Integer ()
        rank v = maybe (Right ()) Left (getIdProvisoRank (getTyVarId v))

freeTyVarSet :: Qual Type -> S.Set TyVar
freeTyVarSet (ps :=> t) =
    S.fromList (orderedFreeTyVarsType t ++ orderedFreeTyVarsPreds ps)

-- Turn an unqualified type (t) into a type scheme over no variables
toScheme :: Type -> Scheme
toScheme t = SchemeVis 0 [] ([] :=> t)
