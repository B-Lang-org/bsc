-- SolvedBinds are sets of solved dictionary bindings.
-- They group recursive and non-recursive dictionary bindings separately.
-- At emission time (getDefls) the groups are
-- normalized: non-recursive bindings that reference recursive ones are
-- promoted into the recursive group, and the remaining non-recursive
-- bindings are put in dependency order (definitions before uses), as
-- required by the positional scoping of the Cletseq they are emitted into.
module SolvedBinds(SolvedBind, mkSolvedBind, SolvedBinds, Bind,
                   markIncoherent, isIncoherent, solvedClass,
                   DirectIncoherence(..), addDirectIncoherence,
                   addBindDeps,
                   sbsEmpty, fromSB, (<++), emptySBs,
                   extractClosures, allBindIds,
                   recursiveBinds, nonRecursiveBinds,
                   bindClasses, bindTypes, directIncoherences,
                   getDefls,
                   getIncoherentIds, computeTransitiveIncoherent) where

import Prelude hiding ((<>))

import Data.List(union, partition, foldl')
import Data.Maybe(listToMaybe)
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
  pPrint d p (SolvedBind bind fv isRec isInc _) =
    text "SolvedBind" <+> braces (
      text "bind:" <+> pPrint d p bind <> semi <+>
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
-- equalities deferred by the fundep improvement that produced it.
-- The binding is only valid evidence if those equalities hold, so
-- they must be visible to extractClosures' completeness walk (an
-- unresolved equality forbids reuse; a solved one is walked through).
addBindDeps :: [Id] -> SolvedBind -> SolvedBind
addBindDeps is sb = sb { freeVars = foldr S.insert (freeVars sb) is }

-- Collection of bindings categorized by recursion.
-- Both lists accumulate newest-first; categorization and dependency
-- order are normalized at emission time (see normalizeSBs).
data SolvedBinds = SolvedBinds {
  recursiveBinds :: [(Bind, S.Set Id)], -- binding and free variables
  nonRecursiveBinds :: [(Bind, S.Set Id)],
  recursiveIds :: S.Set Id,
  nonRecursiveIds :: S.Set Id,
  incoherentIds :: S.Set Id,
  bindClasses :: M.Map Id Class,                   -- class per bind (for allowIncoherent check)
  bindTypes :: M.Map Id Type,                      -- type per bind (for diagnostic messages)
  directIncoherences :: M.Map Id DirectIncoherence -- root cause per directly-incoherent bind
} deriving (Show)

instance Types SolvedBinds where
  apSub s sbs = sbs {
    recursiveBinds = [ ((i, apSub s t, apSub s e), fv) | ((i, t, e), fv) <- recursiveBinds sbs ],
    nonRecursiveBinds = [ ((i, apSub s t, apSub s e), fv) | ((i, t, e), fv) <- nonRecursiveBinds sbs ],
    bindTypes = M.map (apSub s) (bindTypes sbs)
  }
  tv sbs = recTVs `union` nonRecTVs
    where recTVs    = tv [ (t, e) | ((_, t, e), _) <- recursiveBinds sbs ]
          nonRecTVs = tv [ (t, e) | ((_, t, e), _) <- nonRecursiveBinds sbs ]

sbsEmpty :: SolvedBinds -> Bool
sbsEmpty sbs = null (recursiveBinds sbs) && null (nonRecursiveBinds sbs)

-- Create singleton SolvedBinds from SolvedBind
-- Note: Both self-recursive and non-recursive bindings are independent of accum
-- Self-recursive bindings depend only on themselves, fresh variables, and source EPreds
fromSB :: SolvedBind -> SolvedBinds
fromSB (SolvedBind b@(i, t, _) fv isRec isInc cls) =
  if isRec
    then SolvedBinds {
      recursiveBinds = [(b, fv)],
      nonRecursiveBinds = [],
      recursiveIds = S.singleton i,
      nonRecursiveIds = S.empty,
      incoherentIds = if isInc then S.singleton i else S.empty,
      bindClasses = maybe M.empty (M.singleton i) cls,
      bindTypes = M.singleton i t,
      directIncoherences = M.empty
    }
    else SolvedBinds {
      recursiveBinds = [],
      nonRecursiveBinds = [(b, fv)],
      recursiveIds = S.empty,
      nonRecursiveIds = S.singleton i,
      incoherentIds = if isInc then S.singleton i else S.empty,
      bindClasses = maybe M.empty (M.singleton i) cls,
      bindTypes = M.singleton i t,
      directIncoherences = M.empty
    }

infixl 6 <++ -- directional append new <++ old

-- Merge bindings: plain accumulation, newest first.  During solving a
-- binding's rhs references the fresh dictionary ids of its subgoals,
-- which are solved and merged later -- i.e. sit earlier in the
-- newest-first list -- so accumulation order is already close to
-- dependency order.  A binding that discharges against a previously
-- solved (committed) dictionary references an id merged before it;
-- such out-of-chronology references are repaired at emission time
-- (normalizeSBs), not here.
(<++) :: SolvedBinds -> SolvedBinds -> SolvedBinds
new <++ old = SolvedBinds {
    recursiveBinds = recursiveBinds new ++ recursiveBinds old,
    nonRecursiveBinds = nonRecursiveBinds new ++ nonRecursiveBinds old,
    recursiveIds = recursiveIds new `S.union` recursiveIds old,
    nonRecursiveIds = nonRecursiveIds new `S.union` nonRecursiveIds old,
    incoherentIds = incoherentIds new `S.union` incoherentIds old,
    bindClasses = bindClasses new `M.union` bindClasses old,
    bindTypes = bindTypes new `M.union` bindTypes old,
    directIncoherences = directIncoherences new `M.union` directIncoherences old
  }

-- Normalization for emission.
--
-- Non-recursive bindings are emitted as a Cletseq, whose scoping is
-- positional: a binding may only reference bindings emitted before it.
-- The accumulated newest-first order is already definition-before-use
-- except where a binding references a previously solved dictionary, so
-- emission performs a stable topological repair: bindings keep their
-- accumulated relative order except where a reference forces a
-- definition earlier.
--
-- The Cletseq scopes outside the Cletrec of the recursive bindings, so
-- a non-recursive binding that (transitively) references a recursive
-- binding cannot stay in the Cletseq; it is promoted to the recursive
-- group here.
normalizeSBs :: SolvedBinds -> ([(Bind, S.Set Id)], [(Bind, S.Set Id)])
normalizeSBs sbs = checkFVs `seq` (recs, orderBinds nonrecs)
  where
    -- invariant check: the recorded freeVars must cover the
    -- expression's actual free variables, or orderBinds misses edges
    checkFVs =
        let bad = [ (b, S.toList missing, S.toList fv)
                  | (b@(_, _, e), fv) <- recursiveBinds sbs ++
                                         nonRecursiveBinds sbs,
                    let missing = snd (getFVE e) `S.difference` fv,
                    not (S.null missing) ]
        in  if null bad
              then ()
              else internalError ("SolvedBinds.normalizeSBs: freeVars " ++
                                  "out of date:\n" ++ ppReadable bad)
    dependsOn ids (_, fv) = not (S.disjoint fv ids)
    -- "groups" holds the promoted groups, the latest first
    promote rids groups rest =
        case partition (dependsOn rids) rest of
          ([], _) -> (concat (reverse groups), rest)
          (newly, rest') ->
              let rids' = rids `S.union` S.fromList [ i | ((i, _, _), _) <- newly ]
              in  promote rids' (newly : groups) rest'
    (promoted, nonrecs) = promote (recursiveIds sbs) [] (nonRecursiveBinds sbs)
    recs = recursiveBinds sbs ++ promoted

-- Stable topological order, definitions before uses: repeatedly emit
-- the earliest remaining binding all of whose references are already
-- emitted.  Input that is already dependency-ordered is returned
-- unchanged.
orderBinds :: [(Bind, S.Set Id)] -> [(Bind, S.Set Id)]
orderBinds bs =
    let n = length bs
        idx_bs = zip [(0 :: Int)..] bs
        bind_at = M.fromList idx_bs
        -- Construction invariant: idx_bs pairs distinct indices 0..n-1.
        pos_of_id = M.fromList [ (i, k) | (k, ((i, _, _), _)) <- idx_bs ]
        -- positions this binding references (within the group, sans self)
        deps k fv = [ j | i <- S.toList fv,
                          Just j <- [M.lookup i pos_of_id], j /= k ]
        dep_lists = [ (k, deps k fv) | (k, (_, fv)) <- idx_bs ]
        dependents = M.fromListWith (++) [ (j, [k]) | (k, ds) <- dep_lists, j <- ds ]
        indeg0 = M.fromList [ (k, length ds) | (k, ds) <- dep_lists ]
        ready0 = S.fromList [ k | (k, 0) <- M.toList indeg0 ]
        emit (rdy, ind) d =
            let c = M.findWithDefault 1 d ind - 1
                rdy' = if c == 0 then S.insert d rdy else rdy
                ind' = M.insert d c ind
            in  rdy' `seq` ind' `seq` (rdy', ind')
        lookupBind k =
            case M.lookup k bind_at of
              Just b -> b
              Nothing -> internalError ("SolvedBinds.orderBinds: missing index " ++ show k)
        go ready indeg acc
          | S.null ready =
              if length acc == n
                then reverse acc
                else internalError
                       ("SolvedBinds.orderBinds: dependency cycle among " ++
                        "non-recursive bindings:\n" ++
                        ppReadable [ b | (b, _) <- bs ])
          | otherwise =
              let (k, ready') = S.deleteFindMin ready
                  (ready'', indeg') =
                      foldl' emit (ready', indeg)
                             (M.findWithDefault [] k dependents)
              in  go ready'' indeg' (lookupBind k : acc)
    in  go ready0 indeg0 []

-- Compute the transitive closure of incoherence across all bindings: any
-- binding whose free variables reference an incoherent Id is itself incoherent.
-- Works across both recursive and non-recursive bindings simultaneously.
-- Marks newly-incoherent binding Ids with IdPIncoherent and updates incoherentIds.
-- Also propagates DirectIncoherence root-cause info through the closure.
-- Call this once on a fully-merged SolvedBinds before consuming it.
computeTransitiveIncoherent :: SolvedBinds -> SolvedBinds
computeTransitiveIncoherent sbs = sbs {
    recursiveBinds    = map markBind (recursiveBinds sbs),
    nonRecursiveBinds = map markBind (nonRecursiveBinds sbs),
    incoherentIds     = finalIds,
    directIncoherences = propagatedSources
  }
  where
    direct = incoherentIds sbs
    allBindings = recursiveBinds sbs ++ nonRecursiveBinds sbs
    finalIds = go direct
    go known
      | S.null newIds = known
      | otherwise    = go (known `S.union` newIds)
      where newIds = S.fromList [ i | ((i, _, _), fv) <- allBindings
                                    , not (S.member i known)
                                    , not (S.disjoint fv known) ]
    markBind b@((i, t, e), fv)
      | S.member i finalIds && not (S.member i direct) =
          ((addIdProp i IdPIncoherent, t, e), fv)
      | otherwise = b
    -- Propagate root-cause DirectIncoherence through the transitive closure:
    -- for each newly-transitively-incoherent bind, inherit the source from
    -- the first free var that already has a known source.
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
    propagatedSources = propagateSources (directIncoherences sbs)

-- Record the root cause of a direct incoherent match for the given dict Id.
-- Called from sat after niceTypes provides the pretty-printed pred/inst strings.
addDirectIncoherence :: Id -> DirectIncoherence -> SolvedBinds -> SolvedBinds
addDirectIncoherence i di sbs =
  sbs { directIncoherences = M.insert i di (directIncoherences sbs) }

emptySBs :: SolvedBinds
emptySBs = SolvedBinds {
             recursiveBinds = [],
             nonRecursiveBinds = [],
             recursiveIds = S.empty,
             nonRecursiveIds = S.empty,
             incoherentIds = S.empty,
             bindClasses = M.empty,
             bindTypes = M.empty,
             directIncoherences = M.empty
           }

-- Closures of bindings for reuse elsewhere.  Returns the test for an
-- acceptable root and the function that extracts the bindings
-- reachable from a list of accepted roots (each binding once, in the
-- order in which the bindings were accumulated, so that the order of
-- the result never depends on the order of Id).
--
-- A root is accepted only if it is bound here and its closure never
-- references an id in the forbidden set (the dictionary of an
-- unsolved predicate or an in-scope given) and never passes through
-- a binding marked incoherent (evidence from an incoherent instance
-- match is information-dependent and must not be frozen for reuse).
-- References to ids bound nowhere in this collection (top-level
-- instance ids, pooled dictionaries) are permitted; their validity
-- is the caller's scoping concern.
extractClosures :: S.Set Id -> SolvedBinds -> (Id -> Bool, [Id] -> SolvedBinds)
extractClosures forbidden sbs = (usable, closure)
  where
    incoh = incoherentIds sbs
    tagged = [ (b, fv, True)  | (b, fv) <- recursiveBinds sbs ] ++
             [ (b, fv, False) | (b, fv) <- nonRecursiveBinds sbs ]
    -- Construction invariant: dictionary binding ids in sbs are distinct.
    fv_map = M.fromList [ (i, fv) | ((i, _, _), fv, _) <- tagged ]
    -- the bindings that reference each id
    users = M.fromListWith (++)
              [ (j, [i]) | ((i, _, _), fv, _) <- tagged, j <- S.toList fv ]
    -- A binding cannot be reused if it is marked incoherent, is itself
    -- forbidden or references a forbidden id; neither can any binding
    -- that references one that cannot.  One backward walk over the
    -- references decides all bindings, cycles included.
    unusable0 = [ i | ((i, _, _), fv, _) <- tagged,
                      i `S.member` incoh || hasIdProp i IdPIncoherent ||
                      i `S.member` forbidden ||
                      not (S.disjoint fv forbidden) ]
    spread bad [] = bad
    spread bad (i:is)
      | i `S.member` bad = spread bad is
      | otherwise = spread (S.insert i bad) (M.findWithDefault [] i users ++ is)
    unusable = spread S.empty unusable0
    usable r = r `M.member` fv_map && r `S.notMember` unusable
    reach seen [] = seen
    reach seen (i:is)
      | i `S.member` seen = reach seen is
      | otherwise =
          case M.lookup i fv_map of
            Nothing -> reach seen is
            Just fv -> reach (S.insert i seen) (S.toList fv ++ is)
    closure roots =
      let reached = reach S.empty roots
          collected = [ x | x@((i, _, _), _, _) <- tagged, i `S.member` reached ]
          classes = M.restrictKeys (bindClasses sbs) reached
          types = M.restrictKeys (bindTypes sbs) reached
      in  -- evaluated here, so that the result does not keep the
          -- other bindings of "sbs" alive
          length collected `seq` classes `seq` types `seq`
          SolvedBinds {
            recursiveBinds = [ (b, fv) | (b, fv, True) <- collected ],
            nonRecursiveBinds = [ (b, fv) | (b, fv, False) <- collected ],
            recursiveIds = S.fromList [ i | ((i, _, _), _, True) <- collected ],
            nonRecursiveIds = S.fromList [ i | ((i, _, _), _, False) <- collected ],
            incoherentIds = S.empty,
            bindClasses = classes,
            bindTypes = types,
            directIncoherences = M.empty
          }

allBindIds :: SolvedBinds -> S.Set Id
allBindIds sbs = recursiveIds sbs `S.union` nonRecursiveIds sbs

instance PPrint SolvedBinds where
  pPrint d p sbs =
    text "SolvedBinds" <+> braces (
      text "rec:" <+> pPrint d p (recursiveBinds sbs) <> semi <+>
      text "nonRec:" <+> pPrint d p (nonRecursiveBinds sbs)
    )

-- The recursive and the non-recursive definitions for emission, from
-- one normalization.
getDefls :: SolvedBinds -> ([CDefl], [CDefl])
getDefls sbs = (map (mkDefl . fst) recs, map (mkDefl . fst) nonrecs)
  where (recs, nonrecs) = normalizeSBs sbs

getIncoherentIds :: SolvedBinds -> S.Set Id
getIncoherentIds = incoherentIds
