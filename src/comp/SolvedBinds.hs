-- SolvedBinds are collections of solved dictionary bindings.
-- At emission time (getDefls) the groups are normalized: non-recursive
-- bindings that reference recursive ones are promoted into the recursive
-- group, and the remaining non-recursive bindings are put in dependency
-- order (definitions before uses), as required by the positional scoping
-- of the Cletseq they are emitted into.
module SolvedBinds(SolvedBind, mkSolvedBind, SolvedBinds, Bind,
                   markIncoherent, isIncoherent, solvedClass,
                   DirectIncoherence(..), addDirectIncoherence,
                   addBindDeps,
                   sbsEmpty, sbsHasRec, sbsHasIncoh, sbsHasDirectIncoh, sbsIsGround,
                   fromSB, (<++), emptySBs,
                   wrapPoolSB, ShallowItem(..), shallowPoolItems,
                   recursiveBinds, nonRecursiveBinds,
                   bindClasses, bindTypes, directIncoherences,
                   getDefls,
                   getIncoherentIds, computeTransitiveIncoherent) where

import Prelude hiding ((<>))

import Data.List(union, partition, foldl')
import Data.Maybe(listToMaybe)
import qualified Data.IntMap.Strict as IM
import qualified Data.IntSet as IS
import qualified Data.Set as S
import qualified Data.Map.Strict as M

import ErrorUtil(internalError)
import Id
import CSyntax
import CSyntaxTypes()
import CFreeVars(getFVE)
import PPrint
import Position
import Pred(Class, Pred)
import Subst

-- Dictionary binding representation
-- The CExpr produces the dictionary value by constructing it or referring to another dictionary
type Bind = (Id, Type, CExpr)

mkDefl :: Bind -> CDefl
mkDefl (i, t, e) = CLValueSign (CDefT i [] (CQType [] t) [CClause [] [] e]) []

-- Root cause of a direct incoherent match, for use in transitive-incoherence warnings.
data DirectIncoherence = DirectIncoherence {
  diPred :: Pred,    -- the pred being satisfied (after final substitution)
  diInst :: Pred,    -- the incoherent instance head (after final substitution)
  diPos  :: Position -- position where the direct match occurred
} deriving (Show)

data SolvedBind = SolvedBind {
  bind :: Bind,
  freeVars :: S.Set Id,
  isRecursive :: Bool,
  isIncoherent :: Bool,
  solvedClass :: Maybe Class  -- the class this bind resolves (for allowIncoherent check)
} deriving (Show)

instance PPrint SolvedBind where
  pPrint d p (SolvedBind b fv isRec isInc _) =
    text "SolvedBind" <+> braces (
      text "bind:" <+> pPrint d p b <> semi <+>
      text "freeVars:" <+> pPrint d p fv <> semi <+>
      text "isRecursive:" <+> pPrint d p isRec <> semi <+>
      text "isIncoherent:" <+> pPrint d p isInc
    )

mkSolvedBind :: Bind -> Bool -> SolvedBind
mkSolvedBind b@(_,_,e) isRec =
  SolvedBind { bind = b, freeVars = snd (getFVE e), isRecursive = isRec,
               isIncoherent = False, solvedClass = Nothing }

markIncoherent :: SolvedBind -> SolvedBind
markIncoherent sb = sb { bind = mark (bind sb), isIncoherent = True }
  where mark (i, t, e) = (addIdProp i IdPIncoherent, t, e)

-- Record additional semantic dependencies of a binding that its
-- expression does not reference: the dictionaries of the numeric
-- equalities and associated-type-function expansions deferred by the
-- reduction that produced it.
addBindDeps :: [Id] -> SolvedBind -> SolvedBind
addBindDeps is sb = sb { freeVars = foldr S.insert (freeVars sb) is }

typeIsGround :: Type -> Bool
typeIsGround (TVar _)   = False
typeIsGround (TCon _)   = True
typeIsGround (TAp l r)  = typeIsGround l && typeIsGround r
typeIsGround (TGen _ _) = True
typeIsGround _          = False

dictExprIsGround :: CExpr -> Bool
dictExprIsGround (CVar _)           = True
dictExprIsGround (CApply f args)    = dictExprIsGround f && all dictExprIsGround args
dictExprIsGround (CTApply f ts)     = all typeIsGround ts && dictExprIsGround f
dictExprIsGround (CStructT ct flds) = typeIsGround ct && all (dictExprIsGround . snd) flds
dictExprIsGround (CSelectT _ _)     = True
dictExprIsGround (CLitT ct _)       = typeIsGround ct
dictExprIsGround (CConT _ _ args)   = all dictExprIsGround args
dictExprIsGround e                  = null (tv e)

sbGround :: SolvedBind -> Bool
sbGround (SolvedBind (_, t, e) _ _ _ _) = typeIsGround t && dictExprIsGround e

-- Catenable tree of solved bindings, newest-first left-to-right.
-- Summary booleans let (<++), sbsEmpty, incoherence checks, and apSub on
-- ground subtrees run in O(1) without traversing nested derivations.
data SolvedBinds
  = SBEmpty
  | SBLeaf !Bool !SolvedBind
  | SBSub {-# UNPACK #-} !Int !Id !Type !(Maybe Class) !Bool !SolvedBinds
  | SBCat !Bool !Bool !Bool !Bool !SolvedBinds !SolvedBinds
  | SBDirectIncoh !Id !DirectIncoherence !SolvedBinds
  deriving (Show)

sbsEmpty :: SolvedBinds -> Bool
sbsEmpty SBEmpty                   = True
sbsEmpty (SBDirectIncoh _ _ inner) = sbsEmpty inner
sbsEmpty _                         = False

sbsHasRec :: SolvedBinds -> Bool
sbsHasRec SBEmpty                   = False
sbsHasRec (SBLeaf _ sb)             = isRecursive sb
sbsHasRec (SBSub {})                = False
sbsHasRec (SBCat r _ _ _ _ _)       = r
sbsHasRec (SBDirectIncoh _ _ inner) = sbsHasRec inner

sbsHasIncoh :: SolvedBinds -> Bool
sbsHasIncoh SBEmpty                   = False
sbsHasIncoh (SBLeaf _ sb)             = isIncoherent sb
sbsHasIncoh (SBSub {})                = False
sbsHasIncoh (SBCat _ ic _ _ _ _)      = ic
sbsHasIncoh (SBDirectIncoh _ _ inner) = sbsHasIncoh inner

sbsHasDirectIncoh :: SolvedBinds -> Bool
sbsHasDirectIncoh SBEmpty             = False
sbsHasDirectIncoh (SBLeaf {})         = False
sbsHasDirectIncoh (SBSub {})          = False
sbsHasDirectIncoh (SBCat _ _ d _ _ _) = d
sbsHasDirectIncoh (SBDirectIncoh {})  = True

sbsIsGround :: SolvedBinds -> Bool
sbsIsGround SBEmpty                   = True
sbsIsGround (SBLeaf g _)              = g
sbsIsGround (SBSub _ _ _ _ g _)       = g
sbsIsGround (SBCat _ _ _ g _ _)       = g
sbsIsGround (SBDirectIncoh _ _ inner) = sbsIsGround inner

emptySBs :: SolvedBinds
emptySBs = SBEmpty

fromSB :: SolvedBind -> SolvedBinds
fromSB sb = SBLeaf (sbGround sb) sb

wrapPoolSB :: Int -> Id -> Type -> Maybe Class -> SolvedBinds -> SolvedBinds
wrapPoolSB eid rid rty rcls inner =
  SBSub eid rid rty rcls (typeIsGround rty && sbsIsGround inner) inner

infixl 6 <++ -- directional append new <++ old

(<++) :: SolvedBinds -> SolvedBinds -> SolvedBinds
SBEmpty <++ old = old
new <++ SBEmpty = new
new <++ old =
  SBCat (sbsHasRec new || sbsHasRec old)
        (sbsHasIncoh new || sbsHasIncoh old)
        (sbsHasDirectIncoh new || sbsHasDirectIncoh old)
        (sbsIsGround new && sbsIsGround old)
        new old

instance Types SolvedBinds where
  apSub s sbs0
    | isNullSubst s || sbsIsGround sbs0 = sbs0
    | otherwise = go sbs0
    where
      go SBEmpty = SBEmpty
      go l@(SBLeaf True _) = l
      go (SBLeaf False sb@(SolvedBind (i, t, e) _ _ _ _)) =
        let t' = apSub s t
            e' = apSub s e
            sb' = sb { bind = (i, t', e') }
        in  SBLeaf (sbGround sb') sb'
      go sub@(SBSub eid rid rty rcls grd inner)
        | grd       = sub
        | otherwise =
            let rty'   = apSub s rty
                inner' = go inner
            in  SBSub eid rid rty' rcls (typeIsGround rty' && sbsIsGround inner') inner'
      go cat@(SBCat r ic dic grd new old)
        | grd       = cat
        | otherwise =
            let new' = go new
                old' = go old
            in  SBCat r ic dic (sbsIsGround new' && sbsIsGround old') new' old'
      go (SBDirectIncoh i di inner) = SBDirectIncoh i di (go inner)

  tv sbs
    | sbsIsGround sbs = []
    | otherwise       = recTVs `union` nonRecTVs
    where (recs, nonrecs) = collectBinds sbs
          recTVs    = tv [ (t, e) | ((_, t, e), _) <- recs ]
          nonRecTVs = tv [ (t, e) | ((_, t, e), _) <- nonrecs ]

-- One item in the shallow view of a SolvedBinds frame: stops at SBSub
-- boundaries so DictPool.extractClosure inspects only the current
-- derivation's own bindings and child entry references.
data ShallowItem
  = ShallowBind !Bind !(S.Set Id) !(Maybe Class)
  | ShallowSub {-# UNPACK #-} !Int !Id !Type !(Maybe Class)

shallowPoolItems :: SolvedBinds -> [ShallowItem]
shallowPoolItems sbs0 = go sbs0 []
  where
    go SBEmpty acc = acc
    go (SBLeaf _ (SolvedBind b fv False _ cls)) acc = ShallowBind b fv cls : acc
    go (SBLeaf _ (SolvedBind _ _ True _ _)) acc = acc
    go (SBSub eid rid rty rcls _ _) acc = ShallowSub eid rid rty rcls : acc
    go (SBCat _ _ _ _ new old) acc = go new (go old acc)
    go (SBDirectIncoh _ _ inner) acc = go inner acc

collectBinds :: SolvedBinds -> ([(Bind, S.Set Id)], [(Bind, S.Set Id)])
collectBinds sbs0 = go sbs0 ([], [])
  where
    go SBEmpty acc = acc
    go (SBLeaf _ (SolvedBind b fv isRec _ _)) (recs, nonrecs)
      | isRec     = ((b, fv) : recs, nonrecs)
      | otherwise = (recs, (b, fv) : nonrecs)
    go (SBSub _ _ _ _ _ inner) acc = go inner acc
    go (SBCat _ _ _ _ new old) acc = go new (go old acc)
    go (SBDirectIncoh _ _ inner) acc = go inner acc

recursiveBinds :: SolvedBinds -> [(Bind, S.Set Id)]
recursiveBinds sbs
  | not (sbsHasRec sbs) = []
  | otherwise           = fst (collectBinds sbs)

nonRecursiveBinds :: SolvedBinds -> [(Bind, S.Set Id)]
nonRecursiveBinds = snd . collectBinds

bindClasses :: SolvedBinds -> M.Map Id Class
bindClasses sbs0 = go sbs0 M.empty
  where
    go SBEmpty acc = acc
    go (SBLeaf _ (SolvedBind (i, _, _) _ _ _ (Just cls))) acc = M.insert i cls acc
    go (SBLeaf _ (SolvedBind _ _ _ _ Nothing)) acc = acc
    go (SBSub _ _ _ _ _ inner) acc = go inner acc
    go (SBCat _ _ _ _ new old) acc = go new (go old acc)
    go (SBDirectIncoh _ _ inner) acc = go inner acc

bindTypes :: SolvedBinds -> M.Map Id Type
bindTypes sbs0 = go sbs0 M.empty
  where
    go SBEmpty acc = acc
    go (SBLeaf _ (SolvedBind (i, t, _) _ _ _ _)) acc = M.insert i t acc
    go (SBSub _ _ _ _ _ inner) acc = go inner acc
    go (SBCat _ _ _ _ new old) acc = go new (go old acc)
    go (SBDirectIncoh _ _ inner) acc = go inner acc

directIncoherences :: SolvedBinds -> M.Map Id DirectIncoherence
directIncoherences sbs0
  | not (sbsHasDirectIncoh sbs0) = M.empty
  | otherwise = go sbs0 M.empty
  where
    go SBEmpty acc = acc
    go (SBLeaf {}) acc = acc
    go (SBSub {}) acc = acc
    go (SBCat _ _ d _ new old) acc
      | not d     = acc
      | otherwise = go new (go old acc)
    go (SBDirectIncoh i di inner) acc = M.insert i di (go inner acc)

getIncoherentIds :: SolvedBinds -> S.Set Id
getIncoherentIds sbs0
  | not (sbsHasIncoh sbs0) = S.empty
  | otherwise = go sbs0 S.empty
  where
    go SBEmpty acc = acc
    go (SBLeaf _ (SolvedBind (i, _, _) _ _ isInc _)) acc
      | isInc     = S.insert i acc
      | otherwise = acc
    go (SBSub {}) acc = acc
    go (SBCat _ ic _ _ new old) acc
      | not ic    = acc
      | otherwise = go new (go old acc)
    go (SBDirectIncoh _ _ inner) acc = go inner acc

-- Normalization for emission.
--
-- 1. Promote to recursive any non-recursive binding that transitively
--    references a recursive binding (Cletseq sits outside Cletrec, so
--    a Cletseq binding cannot see a Cletrec-bound id).
-- 2. Topologically sort the remaining non-recursive bindings so each
--    definition precedes its uses, as Cletseq requires.
normalizeSBs :: SolvedBinds -> ([(Bind, S.Set Id)], [(Bind, S.Set Id)])
normalizeSBs sbs = checkFVs `seq` (recs, orderBinds nonrecs)
  where
    (rawRecs, rawNonRecs) = collectBinds sbs
    -- invariant check: the recorded freeVars must cover the
    -- expression's actual free variables, or orderBinds misses edges
    checkFVs =
        let bad = [ (b, S.toList missing, S.toList fv)
                  | (b@(_, _, e), fv) <- rawRecs ++ rawNonRecs,
                    let missing = snd (getFVE e) `S.difference` fv,
                    not (S.null missing) ]
        in  if null bad
              then ()
              else internalError
                     ("SolvedBinds.normalizeSBs: missing freeVars:\n" ++
                      ppReadable bad)
    promote rids groups rest =
        case partition (\ (_, fv) -> not (S.disjoint fv rids)) rest of
          ([], rest') -> (concat (reverse groups), rest')
          (newly, rest') ->
              let rids' = rids `S.union` S.fromList [ i | ((i, _, _), _) <- newly ]
              in  promote rids' (newly : groups) rest'
    (promoted, nonrecs)
      | null rawRecs = ([], rawNonRecs)
      | otherwise    = promote (S.fromList [ i | ((i, _, _), _) <- rawRecs ]) [] rawNonRecs
    recs = rawRecs ++ promoted

-- Stable topological order, definitions before uses: repeatedly emit
-- the earliest remaining binding all of whose references are already
-- emitted.  Input that is already dependency-ordered is returned
-- unchanged.
orderBinds :: [(Bind, S.Set Id)] -> [(Bind, S.Set Id)]
orderBinds [] = []
orderBinds bs =
    let n = length bs
        idx_bs = zip [(0 :: Int)..] bs
        bind_at = IM.fromList idx_bs
        -- Construction invariant: idx_bs pairs distinct indices 0..n-1.
        pos_of_id = M.fromList [ (i, k) | (k, ((i, _, _), _)) <- idx_bs ]
        -- positions this binding references (within the group, sans self)
        deps k fv = [ j | i <- S.toList fv,
                           Just j <- [M.lookup i pos_of_id], j /= k ]
        dep_lists = [ (k, deps k fv) | (k, (_, fv)) <- idx_bs ]
        dependents = IM.fromListWith (++) [ (j, [k]) | (k, ds) <- dep_lists, j <- ds ]
        indeg0 = IM.fromList [ (k, length ds) | (k, ds) <- dep_lists ]
        ready0 = IS.fromList [ k | (k, 0) <- IM.toList indeg0 ]
        emit (rdy, ind) d =
            let c = IM.findWithDefault 1 d ind - 1
                rdy' = if c == 0 then IS.insert d rdy else rdy
                ind' = IM.insert d c ind
            in  rdy' `seq` ind' `seq` (rdy', ind')
        lookupBind k =
            case IM.lookup k bind_at of
              Just b -> b
              Nothing -> internalError ("SolvedBinds.orderBinds: missing index " ++ show k)
        go ready indeg count acc
          | IS.null ready =
              if count == n
                then reverse acc
                else internalError
                       ("SolvedBinds.orderBinds: dependency cycle among " ++
                        "non-recursive bindings:\n" ++
                        ppReadable [ b | (b, _) <- bs ])
          | otherwise =
              let (k, ready') = IS.deleteFindMin ready
                  (ready'', indeg') =
                      foldl' emit (ready', indeg)
                             (IM.findWithDefault [] k dependents)
                  count' = count + 1
              in  count' `seq` go ready'' indeg' count' (lookupBind k : acc)
    in  go ready0 indeg0 0 []

-- Compute the transitive closure of incoherence across all bindings: any
-- binding whose free variables reference an incoherent Id is itself incoherent.
-- Marks newly-discovered incoherent bindings with IdPIncoherent on their Id.
-- Also propagates DirectIncoherence root-cause info through the closure.
-- Call this once on a fully-merged SolvedBinds before consuming it.
computeTransitiveIncoherent :: SolvedBinds -> SolvedBinds
computeTransitiveIncoherent sbs
  | not (sbsHasIncoh sbs) = sbs
  | otherwise = foldr (uncurry SBDirectIncoh) markedTree (M.toList extraSources)
  where
    direct = getIncoherentIds sbs
    origSources = directIncoherences sbs
    (recs, nonrecs) = collectBinds sbs
    allBindings = recs ++ nonrecs
    finalIds = go direct
    go known
      | S.null newIds = known
      | otherwise     = go (known `S.union` newIds)
      where newIds = S.fromList [ i | ((i, _, _), fv) <- allBindings
                                    , not (S.member i known)
                                    , not (S.disjoint fv known) ]
    markTree SBEmpty = SBEmpty
    markTree l@(SBLeaf g sb@(SolvedBind (i, t, e) _ _ _ _))
      | S.member i finalIds && not (S.member i direct) =
          SBLeaf g (sb { bind = (addIdProp i IdPIncoherent, t, e), isIncoherent = True })
      | otherwise = l
    markTree (SBSub _ _ _ _ _ inner) = markTree inner
    markTree (SBCat r _ dic g new old) =
      let new' = markTree new
          old' = markTree old
      in  SBCat r (sbsHasIncoh new' || sbsHasIncoh old') dic g new' old'
    markTree (SBDirectIncoh i di inner) = SBDirectIncoh i di (markTree inner)

    markedTree
      | S.size finalIds == S.size direct = sbs
      | otherwise                        = markTree sbs

    propagateSources known
      | M.null newEntries = known
      | otherwise = propagateSources (M.union known newEntries)
      where
        newEntries = M.fromList
          [ (i, src)
          | ((i, _, _), fv) <- allBindings
          , S.member i finalIds
          , not (M.member i known)
          , Just src <- [listToMaybe [s | j <- S.toList fv
                                        , Just s <- [M.lookup j known]]]
          ]
    propagatedSources = propagateSources origSources
    extraSources = M.difference propagatedSources origSources

-- Record the root cause of a direct incoherent match for the given dict Id.
-- Called from sat for every incoherent match, complete or partial.
addDirectIncoherence :: Id -> DirectIncoherence -> SolvedBinds -> SolvedBinds
addDirectIncoherence = SBDirectIncoh

instance PPrint SolvedBinds where
  pPrint d p sbs =
    text "SolvedBinds" <+> braces (
      text "rec:" <+> pPrint d p (recursiveBinds sbs) <> semi <+>
      text "nonRec:" <+> pPrint d p (nonRecursiveBinds sbs)
    )

-- The recursive and the non-recursive definitions for emission, from
-- one normalization.
getDefls :: SolvedBinds -> ([CDefl], [CDefl])
getDefls SBEmpty = ([], [])
getDefls sbs = (map (mkDefl . fst) recs, map (mkDefl . fst) nonrecs)
  where (recs, nonrecs) = normalizeSBs sbs
