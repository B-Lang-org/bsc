{-# LANGUAGE CPP #-}
module PredTrie(
    QueryElem(..),
    PredTrie,
    buildPredTrie,
    sortTrieLeaves,
    lookupPredTrie,
    lookupCandidates,
    allItems,
    predQuery,
    overlapProbeQuery,
) where

#if defined(__GLASGOW_HASKELL__) && (__GLASGOW_HASKELL__ >= 804)
import Prelude hiding ((<>))
#endif

import qualified Data.Map.Strict as M
import qualified Data.Set as S

import Error(internalError)
import CType(Type(..), TyCon(..), TISort(..), TyVar, leftTyCon)
import TypeOps(isPrimTFunName)
import Pred(Pred(..), Class(inputPositions), Candidate(..), expandSyn)

-- ---------------------------------------------------------------------------
-- PredTrie
--
-- A nested-map trie indexed by the head TyCon (via leftTyCon) of each
-- type argument.  Each level corresponds to one type argument position.
-- Keys in the map are Maybe TyCon:
--   Just tc  -- this instance has constructor tc at this position
--   Nothing  -- this instance has a type variable at this position
-- ---------------------------------------------------------------------------

data PredTrie a = Leaf [a]
                | Node (M.Map (Maybe TyCon) (PredTrie a))

-- ---------------------------------------------------------------------------
-- Building the trie
-- ---------------------------------------------------------------------------

-- | Build a sorted trie from items that contain predicates.  The class (and
-- hence its functional dependencies) is taken from the first item's predicate,
-- so the caller need not pass the fundep matrix separately.
-- The leaf-sorting function is applied at construction time so that
-- lookupPredTrie returns items in the caller's preferred order.  It should
-- place more-specific items before less-specific ones: lookupPredTrie already
-- returns items from more-specific branches (concrete constructor) before
-- less-specific branches (type variable), so the leaf ordering should be
-- consistent with that — more-specific items first.  It is a whole-list
-- function, not a comparator, because specificity is only a partial order
-- and a comparison sort of a partial order is not sound (see the caller in
-- MakeSymTab).
-- The item type 'a' is unrestricted, so this works for Inst, EPred, VPred,
-- or any wrapper.
buildPredTrie :: ([a] -> [a]) -> (a -> Pred) -> [a] -> PredTrie a
buildPredTrie _        _      []           = Leaf []
buildPredTrie sortLeaf toPred items@(x:_) =
    let IsIn c _ = toPred x
    in sortTrieLeaves sortLeaf $ buildRaw (\y -> predTrieKey (inputPositions c) (toPred y)) items

buildRaw :: (a -> [Maybe TyCon]) -> [a] -> PredTrie a
buildRaw keyOf items@(x:_) =
    foldr (insertItem keyOf) (emptyForKey (keyOf x)) items
buildRaw _ [] = internalError "PredTrie.buildRaw: empty list"

-- An empty trie with the right depth for a given key.
emptyForKey :: [Maybe TyCon] -> PredTrie a
emptyForKey []    = Leaf []
emptyForKey (_:_) = Node M.empty

-- Insert one item into the trie.
insertItem :: (a -> [Maybe TyCon]) -> a -> PredTrie a -> PredTrie a
insertItem keyOf item = go (keyOf item)
  where
    go []     (Leaf ys) = Leaf (item : ys)
    go (k:ks) (Node m)  =
        let sub  = M.findWithDefault (emptyForKey ks) k m
            sub' = go ks sub
        in  Node (M.insert k sub' m)
    go key trie = internalError ("PredTrie.insertItem: key/trie depth mismatch" ++
                                 " (key remaining=" ++ show (length key) ++
                                 ", trie=" ++ trieShape trie ++ ")")

trieShape :: PredTrie a -> String
trieShape (Leaf xs) = "Leaf[" ++ show (length xs) ++ "]"
trieShape (Node _)  = "Node"

-- | Sort the items in each leaf using a whole-list sorting function.
-- Use this once at build time so that lookupPredTrie returns items in order.
sortTrieLeaves :: ([a] -> [a]) -> PredTrie a -> PredTrie a
sortTrieLeaves f (Leaf xs) = Leaf (f xs)
sortTrieLeaves f (Node m)  = Node (M.map (sortTrieLeaves f) m)

-- ---------------------------------------------------------------------------
-- Querying the trie
--
-- Each type argument position in the query is classified as one of:
--
--   Free  -- a head that may come to be any type: an unevaluated type
--            function, a head that is neither a constructor nor a
--            variable, or a variable position of an instance head in
--            an overlap probe.  (A type-variable head of a predicate
--            is Bound or Var, below.)
--            Probe ALL branches of the trie at this level.
--
--   Bound -- a rigid/skolem type variable; cannot be unified away.
--            Only items with a variable at this position can match.
--            Probe only the Nothing branch.
--
--   Con tc -- the head constructor is tc (possibly applied to args).
--             Items with the same constructor OR a variable can match.
--             Probe the Just tc branch AND the Nothing branch.
--
--   Var    -- a type variable, bare or applied to arguments, at a
--            pure-input position of a predicate being resolved against
--            the instances.  A one-way match binds the item's variables
--            to the query's types, never the reverse, so only items with
--            a variable at this position can match: lookupCandidates
--            marks the others ruled out; lookupPredTrie treats it as
--            Free, for walks that unify.
-- ---------------------------------------------------------------------------

data QueryElem = Free | Bound | Con TyCon | Var
    deriving (Show, Eq)

-- | Collect all items whose trie key is compatible with the given query.
-- The result is a superset of matching instances; the type checker's
-- unification will filter to the actual matches.
lookupPredTrie :: [QueryElem] -> PredTrie a -> [a]
lookupPredTrie []     (Leaf xs) = xs
lookupPredTrie []     (Node _)  = internalError "PredTrie.lookupPredTrie: query too short"
lookupPredTrie (_:_)  (Leaf []) = []   -- empty trie at any depth: no instances
lookupPredTrie (_:_)  (Leaf _)  = internalError "PredTrie.lookupPredTrie: query too long (items at leaf)"
lookupPredTrie (q:qs) (Node m)  =
    case q of
        -- Concrete constructor: check same-constructor instances first, then
        -- catch-alls (Nothing branch).
        Con tc  -> descend (Just tc) ++ descend Nothing
        -- Rigid variable: only catch-all instances can match.
        Bound   -> descend Nothing
        -- Free: any instance could match.  Return concrete-constructor
        -- branches before the Nothing (catch-all) branch so that more-specific
        -- instances are encountered first by the type checker's scan.
        -- (M.elems would put Nothing first since Nothing < Just in Map order.)
        Free    -> allBranches
        -- Variable head: every item, as for Free; this is the lookup for
        -- walks that unify with the items (lookupCandidates is the one
        -- that marks the ruled-out ones).
        Var     -> allBranches
  where
    descend k = maybe [] (lookupPredTrie qs) (M.lookup k m)
    allBranches = let (_, m_nothing, justBranches) = M.splitLookup Nothing m
                  in  concatMap (lookupPredTrie qs) (M.elems justBranches)
                      ++ maybe [] (lookupPredTrie qs) m_nothing

-- The items lookupPredTrie returns for the query, in its order, each
-- marked Try or RuledOut: at a Var position the items under the
-- constructor branches are ruled out, because match (Unify.hs) binds
-- the item's variables to the query's types and never the reverse, so
-- an item whose head at that position is a constructor (a TCon, or a
-- TAp with a TCon at its left) can never match the query's variable
-- head there, whatever the rest of the query; the items under the
-- variable branch go on being classified by the rest of the query.
-- The ruled-out items are listed rather than dropped, in their place,
-- because the instance walk (TCMisc.reducePred) still owes each of
-- them the capture check it made when it tried every instance; so,
-- when some item is left to try,
--   map candidateInst (lookupCandidates qs t) == lookupPredTrie qs t.
-- When no item is left to try, the result is empty: the walk could
-- only pass every item over, and the list is not built for that.
lookupCandidates :: [QueryElem] -> PredTrie a -> [Candidate a]
lookupCandidates qs0 t0
    | hasTryCandidate qs0 t0 = go Try qs0 t0
    | otherwise              = []
  where
    go :: (a -> Candidate a) -> [QueryElem] -> PredTrie a -> [Candidate a]
    go mark []     (Leaf xs) = map mark xs
    go _    []     (Node _)  = internalError "PredTrie.lookupCandidates: query too short"
    go _    (_:_)  (Leaf []) = []
    go _    (_:_)  (Leaf _)  = internalError "PredTrie.lookupCandidates: query too long (items at leaf)"
    go mark (q:qs) (Node m)  =
        case q of
          Con tc -> descend mark (Just tc) ++ descend mark Nothing
          Bound  -> descend mark Nothing
          Free   -> branches mark
          Var    -> branches RuledOut
      where
        descend mark' k = maybe [] (go mark' qs) (M.lookup k m)
        -- the constructor branches, with the given mark, then the
        -- variable branch, as lookupPredTrie orders them
        branches mark' =
            let (_, m_nothing, justBranches) = M.splitLookup Nothing m
            in  concatMap (go mark' qs) (M.elems justBranches)
                ++ maybe [] (go mark qs) m_nothing

-- Whether lookupCandidates has an item to try for the query, found
-- without building its list: an item is marked Try unless its path
-- takes a constructor branch at a Var position, so only the variable
-- branch is followed there.
hasTryCandidate :: [QueryElem] -> PredTrie a -> Bool
hasTryCandidate []     (Leaf xs) = not (null xs)
hasTryCandidate []     (Node _)  = internalError "PredTrie.hasTryCandidate: query too short"
hasTryCandidate (_:_)  (Leaf []) = False
hasTryCandidate (_:_)  (Leaf _)  = internalError "PredTrie.hasTryCandidate: query too long (items at leaf)"
hasTryCandidate (q:qs) (Node m)  =
    case q of
      Con tc -> descend (Just tc) || descend Nothing
      Bound  -> descend Nothing
      Free   -> any (hasTryCandidate qs) (M.elems m)
      Var    -> descend Nothing
  where
    descend k = maybe False (hasTryCandidate qs) (M.lookup k m)

-- | Collect ALL items stored in the trie (e.g. for getInsts).
allItems :: PredTrie a -> [a]
allItems (Leaf xs) = xs
allItems (Node m)  = concatMap allItems (M.elems m)

-- ---------------------------------------------------------------------------
-- Trie key and query building for class predicates
--
-- Instances (or givens) are stored in a PredTrie keyed by the head TyCon
-- (via leftTyCon) of each type argument at the pure-input positions.
-- A position is pure-input when it is False (input) in ALL fundep directions.
-- Nothing = type variable at that position; Just tc = concrete constructor.
--
-- The btvs argument to predQuery controls which type-variable heads in the
-- predicate produce Bound queries (probing only the Nothing branch): those
-- in btvs.  Every other type-variable head produces a Var query (all
-- branches; lookupCandidates marks the items under the constructor
-- branches ruled out).  Pass the actual bound type variable set when Bound
-- is semantically correct (e.g. a givens pool); pass S.empty for no Bound
-- query at all.
-- ---------------------------------------------------------------------------

-- Trie key for a predicate at the given pre-computed positions.
-- Type synonyms are expanded so that keys are in normal form, matching the
-- post-normT predicate types used at query time.
-- Only substitution-stable head constructors (see stableHeadTyCon) are used
-- as keys.  A type-function head (e.g. TAdd) is keyed Nothing so the
-- instance lands in the catch-all branch: it can evaluate to any head as
-- types refine, so it must be visible to every query and to every overlap
-- probe (keying it under its own constructor would hide it from probes for
-- the heads it can evaluate to, silently skipping the overlap check and
-- the incoherence detection against such instances).
predTrieKey :: [Int] -> Pred -> [Maybe TyCon]
predTrieKey positions (IsIn _ ts) =
    [ case leftTyCon (expandSyn (ts !! i)) of
        Just tc | stableHeadTyCon tc -> Just tc
        _                            -> Nothing
    | i <- positions ]

-- | Probe query for overlap checking: given an instance's predicate, build a
-- query that finds all instances that might overlap with it.  Variable positions
-- in the instance key (Nothing) become Free so that cross-branch overlaps are
-- found; concrete positions (Just tc) become Con tc.  Type-function heads are
-- keyed Nothing by predTrieKey and therefore probe Free here, so instances
-- they might overlap with are always found.
overlapProbeQuery :: Pred -> [QueryElem]
overlapProbeQuery p@(IsIn c _) =
    [ case k of { Just tc -> Con tc; Nothing -> Free }
    | k <- predTrieKey (inputPositions c) p ]

-- | Build a query for a predicate, using the class's pre-computed
-- inputPositions.  Output positions (in the fallback case where all positions
-- are outputs in some fundep direction) use Free; input positions use
-- mkQueryElem, which returns Con tc for concrete non-function heads, Var for
-- type-variable heads and Free for unevaluated type functions.  Pass S.empty
-- for btvs to suppress Bound (e.g. for instance lookup where Bound would hide
-- non-matching concrete instances needed for incoherence detection).
predQuery :: S.Set TyVar -> Pred -> [QueryElem]
predQuery btvs (IsIn c ts) =
    [ mkQueryElem btvs (ts !! i) | i <- inputPositions c ]

-- ---------------------------------------------------------------------------
-- Building queries from predicates
-- ---------------------------------------------------------------------------

-- | True when a TyCon head is stable under substitution and normalization:
-- ordinary type constructors and numeric/string literals.  False for heads
-- that can still evaluate or expand to a different head as types refine:
--   - primitive numeric/string type functions (TAdd, TMul, TLog, etc.);
--   - associated type functions (TIatf), which normT can leave in place
--     when their class predicate is not yet satisfiable ("stuck" ATFs);
--   - type synonyms (TItype), defensively — they are normally expanded
--     before keys and queries are built.
-- Unstable heads must be keyed Nothing on the instance side and must probe
-- ALL trie branches (Free) on the query side; otherwise a query for a
-- pred whose head later evaluates to a concrete constructor would never
-- see the instances under that constructor (e.g. VectorTreeReduce 1,
-- VectorTreeReduce 2), missing both matches and the non-matching-but-
-- unifiable instances that incoherence detection depends on.
stableHeadTyCon :: TyCon -> Bool
stableHeadTyCon (TyCon { tcon_name = i, tcon_sort = s }) =
    case s of
      TItype {} -> False
      TIatf {}  -> False
      _         -> not (isPrimTFunName i)
stableHeadTyCon _ = True  -- TyNum, TyStr

-- | Classify one type argument of the predicate being resolved.
-- An unstable head (type function, stuck ATF) is treated as Free so that
-- all candidate instances are returned for unification-based filtering;
-- a type-variable head is Var (see lookupCandidates).
-- Pass 'S.empty' for btvs to suppress Bound (never emit Bound in queries).
mkQueryElem :: S.Set TyVar -> Type -> QueryElem
mkQueryElem btvs t =
    case leftTyCon t of
        Just tc | stableHeadTyCon tc -> Con tc
        Just _                       -> Free  -- unevaluated type function
        Nothing -> case headVar t of
            Just tv | tv `S.member` btvs -> Bound
            Just _                       -> Var
            Nothing                      -> Free
  where
    -- Walk left through TAp to find the head variable, if any.
    headVar (TVar tv)  = Just tv
    headVar (TAp f _)  = headVar f
    headVar _          = Nothing

