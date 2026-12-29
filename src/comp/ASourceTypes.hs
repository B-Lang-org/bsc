-- Source-type observations are metadata, never hardware liveness roots.
-- Keep their expression equivalence independent of compiler CSE and of the
-- source-location IDs retained by AExpr's derived Ord instance.
module ASourceTypes(SourceTypeInfo, sourceTypeKey, canonicalSourceExpr,
                    isConstant, containsAny, shareableSourceExpr,
                    sourceTypeLookup, anchorSourceTypes,
                    namedSourceTypes, anchorASPackage) where

import qualified Data.IntSet as IS
import qualified Data.Map as M
import qualified Data.Map.Strict as MS
import qualified Data.Set as S
import ASyntax
import Id(getIdString)
import ISyntax(IType)

type SourceTypeInfo = [(AExpr, S.Set IType)]

sourceTypeKey :: AExpr -> AExpr
sourceTypeKey (APrim _ t op es) = APrim defaultAId t op (map sourceTypeKey es)
sourceTypeKey (ASInt _ t v) = ASInt defaultAId t v
sourceTypeKey (ASReal _ t v) = ASReal defaultAId t v
sourceTypeKey (ASStr _ t v) = ASStr defaultAId t v
sourceTypeKey (AMethCall t i m es) = AMethCall t i m (map sourceTypeKey es)
sourceTypeKey (ATuple t es) = ATuple t (map sourceTypeKey es)
sourceTypeKey (ATupleSel t e n) = ATupleSel t (sourceTypeKey e) n
sourceTypeKey (ANoInlineFunCall t i f es) =
    ANoInlineFunCall t i f (map sourceTypeKey es)
sourceTypeKey (AFunCall t i f c es) = AFunCall t i f c (map sourceTypeKey es)
sourceTypeKey (ASAny t e) = ASAny t (fmap sourceTypeKey e)
sourceTypeKey (ASClock t (AClock osc gate)) =
    ASClock t (AClock (sourceTypeKey osc) (sourceTypeKey gate))
sourceTypeKey (ASReset t (AReset e)) = ASReset t (AReset (sourceTypeKey e))
sourceTypeKey (ASInout t (AInout e)) = ASInout t (AInout (sourceTypeKey e))
sourceTypeKey e = e

-- Follow only top-level aliases. Rewriting every nested ASDef would expand
-- the expression DAG; the lazy memo shares each alias class's canonical RHS.
canonicalSourceExpr :: [ADef] -> AExpr -> AExpr
canonicalSourceExpr defs = fst . sized
  where sized = sizedSourceExpr defs

-- The canonical expression together with its number of nodes. The size comes
-- from the expression as given, so asking for it does not build the key.
sizedSourceExpr :: [ADef] -> AExpr -> (AExpr, Int)
sizedSourceExpr defs = canonical
  where memo = M.fromList [(i, definition i t e) | ADef i t e _ <- defs]
        -- An unspecified value is a fresh choice, not a shared expression.
        -- Keep the defining signal's identity, including for a compound RHS
        -- containing such a choice. Real aliases still resolve to that same
        -- identity. Bare unknown observations cannot match every unknown def.
        -- A constant is not a shared expression either: two definitions with
        -- an equal constant value are unrelated signals.
        definition i t e | containsAny e || isConstant e = (ASDef t i, 1)
        definition _ _ e = canonical e
        canonical e@(ASDef _ i) = M.findWithDefault (e, 1) i memo
        canonical e = (sourceTypeKey e, sourceTypeSize maxBound e)

isConstant :: AExpr -> Bool
isConstant (ASInt {}) = True
isConstant (ASReal {}) = True
isConstant (ASStr {}) = True
isConstant _ = False

containsAny :: AExpr -> Bool
containsAny (ASAny {}) = True
containsAny (APrim _ _ _ es) = any containsAny es
containsAny (AMethCall _ _ _ es) = any containsAny es
containsAny (ATuple _ es) = any containsAny es
containsAny (ATupleSel _ e _) = containsAny e
containsAny (ANoInlineFunCall _ _ _ es) = any containsAny es
containsAny (AFunCall _ _ _ _ es) = any containsAny es
containsAny (ASClock _ (AClock osc gate)) = containsAny osc || containsAny gate
containsAny (ASReset _ (AReset e)) = containsAny e
containsAny (ASInout _ (AInout e)) = containsAny e
containsAny _ = False

-- An expression that may share its source types with an equal expression:
-- not a bare constant, and with no unspecified value inside it.
shareableSourceExpr :: AExpr -> Bool
shareableSourceExpr e = not (isConstant e || containsAny e)

-- The number of nodes of an expression, counted no further than one past the
-- limit. sourceTypeKey keeps the shape of an expression, so an expression and
-- its key have the same size. The first argument is counted last, as a tail
-- call: a chain nested in its first argument needs no stack.
sourceTypeSize :: Int -> AExpr -> Int
sourceTypeSize limit = \e -> go e 0
  where go :: AExpr -> Int -> Int
        go _ n | n > limit = n
        go (APrim _ _ _ es) n = goArgs es (n + 1)
        go (AMethCall _ _ _ es) n = goArgs es (n + 1)
        go (ATuple _ es) n = goArgs es (n + 1)
        go (ATupleSel _ e _) n = go e (n + 1)
        go (ANoInlineFunCall _ _ _ es) n = goArgs es (n + 1)
        go (AFunCall _ _ _ _ es) n = goArgs es (n + 1)
        go _ n = n + 1
        goArgs :: [AExpr] -> Int -> Int
        goArgs [] n = n
        goArgs (e:es) n = go e $! goRest es n
        goRest :: [AExpr] -> Int -> Int
        goRest [] n = n
        goRest (e:es) n = goRest es $! go e n

sourceTypeLookup :: [ADef] -> [(AExpr, S.Set IType)] -> AExpr -> S.Set IType
sourceTypeLookup _ [] = const S.empty
sourceTypeLookup defs observations = lookupTypes
  where sized = sizedSourceExpr defs
        entries = [(sized e, ts) | (e, ts) <- observations]
        index = MS.fromListWith S.union [(key, ts) | ((key, _), ts) <- entries]
        -- A caller that asks for every parent of a rewritten expression
        -- probes many expressions that have no entry. Their size answers
        -- most of them, without building a key and comparing it with the
        -- key of a similar, deeper expression.
        sizes = IS.fromList [n | ((_, n), _) <- entries]
        largest = IS.findMax sizes
        lookupTypes e@(ASDef {}) =
            M.findWithDefault S.empty (fst (sized e)) index
        lookupTypes e
            | IS.member (sourceTypeSize largest e) sizes =
                M.findWithDefault S.empty (sourceTypeKey e) index
            | otherwise = S.empty

-- Anchor equivalent observations to existing definitions before their RHSs
-- change or their original aliases disappear. These references are excluded
-- from use-count and reachability analysis. Deduplicate on metadata keys only;
-- distinct ASDef anchors must survive even when they currently have one RHS.
anchorSourceTypes :: [ADef] -> [(AExpr, S.Set IType)] -> [(AExpr, S.Set IType)]
anchorSourceTypes _ [] = []
anchorSourceTypes defs observations = M.elems $ MS.fromListWith combine
    [(sourceTypeKey e, (e, ts)) | (e, ts) <- observations ++ anchors,
                                 not (S.null ts)]
  where lookupTypes = sourceTypeLookup defs observations
        anchors = [(e, ts) | ADef i t _ _ <- defs,
                             let e = ASDef t i
                                 ts = lookupTypes e,
                             not (S.null ts)]
        combine (_, newTypes) (oldExpr, oldTypes) =
            let ts = S.union newTypes oldTypes
            in ts `seq` (oldExpr, ts)

-- All named aliases of the final expressions, plus observed input/state
-- port leaves. The caller restricts this map to actual emitted declarations.
namedSourceTypes :: [ADef] -> [(AExpr, S.Set IType)] -> M.Map String (S.Set IType)
namedSourceTypes _ [] = M.empty
namedSourceTypes defs observations = MS.fromListWith S.union (defined ++ ports)
  where lookupTypes = sourceTypeLookup defs observations
        canonical = canonicalSourceExpr defs
        defined = [(getIdString i, ts) | ADef i t _ _ <- defs,
                                         let ts = lookupTypes (ASDef t i),
                                         not (S.null ts)]
        ports = [(getIdString i, ts) | (e, ts) <- observations,
                                      ASPort _ i <- [canonical e],
                                      not (S.null ts)]

anchorASPackage :: ASPackage -> ASPackage
anchorASPackage pkg
    | null (aspkg_expr_types pkg) = pkg
    | otherwise = pkg {
        aspkg_expr_types = anchorSourceTypes
            (aspkg_values pkg ++ aspkg_inout_values pkg) (aspkg_expr_types pkg) }
