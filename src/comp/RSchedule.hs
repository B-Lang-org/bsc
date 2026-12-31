{-# LANGUAGE CPP #-}
#if MIN_VERSION_GLASGOW_HASKELL(9,1,0,0)
#else
{-
This is needed for ghc 8.8.4 on Ubuntu 22.04 LTS, or else
`instance PPrint RAT` triggers

* Illegal instance declaration for `PPrint RAT'
    (All instance types must be of the form (T t1 ... tn)
     where T is not a synonym.
     Use TypeSynonymInstances if you want to disable this.)

Despite the suggestion of TypeSynonymInstances, only
FlexibleInstances is necessary.
-}
{-# LANGUAGE FlexibleInstances #-}
#endif

-- RSchedule
--
-- This module exports the data type RAT (resource allocation table) and
-- the function "rSchedule" which is used by ASchedule to create the RAT.
--
module RSchedule(
    rSchedule,
    RAT(..),
    PortAlloc(..),
    MuxArb(..),
    ratMethodPorts,
    ratInsertSingleUses,
    resolveRatMuxArb
) where

import Data.List((\\),partition,sortBy)
import qualified Data.List as L
import Data.Maybe(maybeToList)
import Control.Monad(when)
import qualified Data.Map as M
import qualified Data.Set as S
import qualified GraphMap as G
import Eval(NFData(..), rnf3)
import ASyntax(AId)
import AUses(RuleId, MethodId, UniqueUse, MethodUsesMap, MethodUsers,
             getMIdPosition, getUUPos, hasSideEffects, differentArgs,
             useDropCond)
import ErrorMonad(ErrorMonad(..))
import Error(internalError, EMsg, ErrMsg(..))
import Util(ordPair, mapFst)
import Flags(ResourceFlag(..))
import PFPrint(pfpString)
import Id(Id)
import Position(prPosition,getPosition)

import Util({- traces, -} allPairs, uniquePairs)
import Debug.Trace(traceM)
import IOUtil(progArgs)
import PPrint

-- ==============================
-- Traces

trace_ralloc, trace_uugraph :: Bool
trace_ralloc = "-trace-ralloc" `elem` progArgs
trace_uugraph = "-trace-uugraph" `elem` progArgs

-- ==============================
-- Data types

-- How an allocated method port arbitrates among its uses:
--   DirectPort  - single UniqueUse on the port (wired directly, no mux)
--   ParallelMux - multiple uses with pairwise-exclusive callers (PrimMux)
--   PriorityMux - multiple uses arbitrated in schedule order (PrimPriMux)
data MuxArb = DirectPort
            | ParallelMux
            | PriorityMux
    deriving (Eq, Ord, Show)

instance PPrint MuxArb where
    pPrint _ _ DirectPort  = text "direct"
    pPrint _ _ ParallelMux = text "parallel"
    pPrint _ _ PriorityMux = text "priority"

instance NFData MuxArb where
    rnf DirectPort  = ()
    rnf ParallelMux = ()
    rnf PriorityMux = ()

-- An allocated copy (port 1..k) of a method, its mux arbitration
-- discipline, and the uses assigned to it.
data PortAlloc = PortAlloc !Integer !MuxArb [UniqueUse]
    deriving (Eq, Show)

instance NFData PortAlloc where
    rnf (PortAlloc p arb us) = rnf3 p arb us

newtype RAT = RAT (M.Map MethodId [PortAlloc]) -- resource allocation table
    deriving (Eq, Show)

instance NFData RAT where
    rnf (RAT m) = rnf m

mkPortAllocs :: M.Map UniqueUse Integer -> [PortAlloc]
mkPortAllocs uMap =
    [ let uUses = reverse revUses
          arb = case uUses of
                  [_] -> DirectPort
                  _   -> PriorityMux
      in  PortAlloc port arb uUses
    | (port, revUses) <- M.toAscList $
          L.foldl' (\acc (u, p) -> M.insertWith (++) p [u] acc)
                   M.empty
                   (M.toList uMap) ]

portAllocsToPairs :: [PortAlloc] -> [(UniqueUse, Integer)]
portAllocsToPairs ports =
    M.toList (M.fromList [ (u, p) | PortAlloc p _ us <- ports, u <- us ])

-- hack to avoid sorting order differences after switching from a list to a map
sortRatList :: [(MethodId, [(UniqueUse, Integer)])] -> [(MethodId, [(UniqueUse, Integer)])]
sortRatList = sortBy cmp
    where cmp x y = compare (ppString x) (ppString y)

ratToNestedLists :: RAT -> [(MethodId, [(UniqueUse, Integer)])]
ratToNestedLists (RAT m) =
    sortRatList [ (mId, portAllocsToPairs ports) | (mId, ports) <- M.toList m ]

-- Methods and their allocated ports in the canonical RAT order.
ratMethodPorts :: RAT -> [(MethodId, [PortAlloc])]
ratMethodPorts (RAT m) =
    map snd $
        L.sortOn (ppString . fst)
            [ ((mId, portAllocsToPairs ports), (mId, ports))
            | (mId, ports) <- M.toList m ]

-- Insert newly instantiated conflict-free condition wire methods, each
-- having a single unmuxed use on port 1.  Any overlap with an existing
-- method in the RAT is an internal error.
ratInsertSingleUses :: RAT -> [(MethodId, UniqueUse)] -> RAT
ratInsertSingleUses oldRat@(RAT oldMap) entries
    | null entries = oldRat
    | otherwise =
        let newMap = M.fromList
                         [ (mId, [PortAlloc 1 DirectPort [u]])
                         | (mId, u) <- entries ]
            dupErr m _ _ =
                internalError
                    ("Conflict between original RAT and newRatEntries on methodId " ++
                     ppReadable m ++ "\n" ++
                     "Should be impossible because newRatEntries is all about newly instantiated wires.\n" ++
                     "RAT:           " ++ ppReadable oldRat ++ "\n" ++
                     "newRatEntries: " ++ ppReadable (RAT newMap))
        in  RAT (M.unionWithKey dupErr oldMap newMap)

-- Refine multi-use ports from conservative PriorityMux to ParallelMux
-- once scheduling has computed the rule-exclusivity relation: a multi-use
-- port can use a parallel mux iff all of its action/body caller rules are
-- pairwise mutually exclusive (in both directions, since SC edges in
-- ExclusiveRulesDB are directional).
resolveRatMuxArb :: MethodUsesMap -> (RuleId -> RuleId -> Bool) -> RAT -> RAT
resolveRatMuxArb mMap isExcl (RAT ratMap) =
    RAT (M.mapWithKey resolveMethod ratMap)
  where
    resolveMethod mId ports =
        let useUsers = M.fromListWith (\_ old -> old)
                           (mapFst useDropCond (M.findWithDefault [] mId mMap))
            resolvePort pa@(PortAlloc _ DirectPort _) = pa
            resolvePort (PortAlloc p _ uUses) =
                let armRules = [ r
                               | u <- uUses
                               , Just ([], rs, []) <- [M.lookup u useUsers]
                               , r <- rs ]
                    allExcl = and [ isExcl r r' && isExcl r' r
                                  | (r, r') <- uniquePairs armRules
                                  , r /= r' ]
                    arb = if allExcl then ParallelMux else PriorityMux
                in  PortAlloc p arb uUses
        in  map resolvePort ports

instance PPrint RAT where
  pPrint d p = pPrint d p . ratToNestedLists

-- ---------------

type UUGraph = G.GraphMap UniqueUse [UseKind]

type RRM = (RuleId, RuleId, MethodId)
type StkL = [StackItem UniqueUse RRM]

-- We mark UUGraph edges by their kind
-- ActionOf edges can be arbitrated to remove the conflict
-- (in which case the pair tells us the rules to arbitrate).
-- Other edges can't be arb'd, so the info is currently just for debugging?
data UseKind = PredicateOf (RuleId,RuleId)  -- one use is in a rule predicate
             | ActionOf    (RuleId,RuleId)  -- uses are only in rule bodies
             | InstanceOf  (AId,AId)  -- one use is in a submodule instance
     deriving (Eq, Ord, Show)

instance PPrint (UseKind) where
    pPrint d p (PredicateOf x) = text "predicate:" <+> pPrint d p x
    pPrint d p (ActionOf x) = text "action:" <+> pPrint d p x
    pPrint d p (InstanceOf x) = text "instance:" <+> pPrint d p x

data StackItem v r = Vertex (v,[v]) | Edge r

-- ==============================
-- rSchedule

-- assign resources and drop conflicting edges
-- XXX: mapM should be foldM!!!

-- Inputs:
--  * moduleId
--  * rFlag
--  * RMaxs
--  * rMap
--  * areSimult
-- Output:
--  * RAT
--  * [RRM]

rSchedule :: Id -> ResourceFlag -> M.Map MethodId Integer -> MethodUsesMap ->
             (RuleId -> RuleId -> Bool) -> ErrorMonad (RAT,[RRM])
rSchedule moduleId rFlag rMaxs rMap areSimult =
    -- We don't need to worry about keys conflicting when combining xxs
    -- because those keys came from the keys of rMap.
    let concatTuple (xxs,yys) = (RAT (M.unions [ m | RAT m <- xxs ]), concat yys)
        f = rSchedule' moduleId rFlag rMaxs areSimult
    in
        mapM f (M.toList rMap) >>= return . concatTuple . unzip


rSchedule' :: Id -> ResourceFlag -> M.Map MethodId Integer ->
              (RuleId -> RuleId -> Bool) ->
              (MethodId, [(UniqueUse, MethodUsers)]) ->
              ErrorMonad (RAT, [RRM])
rSchedule' moduleId rFlag rMaxs areSimult mu@(mId, uses0) =
    let
        -- XXX condition-insensitive resource allocation
        -- our graph allocation is not smart enough to handle
        -- different expression uses with the same arguments
        -- but different conditions, so we drop them here and in AState.hs
        uses = mapFst useDropCond uses0
        rMax = lookupRes mId rMaxs

        g :: UUGraph
        g = uuGraph areSimult uses rMax

        dropEdges =
            case rFlag of
                RFoff -> -- don't reschedule
                         errDropEdges mId rMax
                RFsimple -> -- reschedule
                            -- arbitrate resource (drop edge in graph)
                            simpleDropEdges moduleId areSimult (mId, uses) rMax
    in do
         when trace_ralloc
             (traceM $ "rSchedule: allocating " ++ show (length uses) ++
                       " uses of " ++ ppString mId ++ "; " ++
                       if rMax == 0 then "no port limit" else show rMax ++
                       " ports available")
         when trace_uugraph
             (traceM $ "rSchedule: uugraph:\n" ++ ppReadable g)
         -- when (rMax <= 0) (verifySC g)
         if length uses > 16 && fromInteger rMax >= length uses
           then let colors = M.fromList (zip (map fst uses) [1..])
                in  return (RAT (M.singleton mId (mkPortAllocs colors)), [])
           else do (colors, drops) <- color rMax dropEdges g
                   return (RAT (M.singleton mId (mkPortAllocs colors)), drops)


-- ==============================
-- Function: uuGraph

-- build a graph with UniqueUse vertices
-- and edges where two uses are simultaneous
uuGraph :: (RuleId -> RuleId -> Bool) ->
           [(UniqueUse, MethodUsers)] ->
           Integer ->
           UUGraph
uuGraph areSimult uUses rMax =
    let
        gVertices = foldr (flip G.addVertex) G.empty [u | (u,_) <- uUses]

        -- edges for uses in rule actions
        --   diff arguments and uses of the same action
        --   (hasSideEffects uUse) are potential resource conflicts,
        --   requiring checking whether the uses are simultaneous (simult)
        --   (two uses of same action are ok if the action is idempotent,
        --   which is captured in the "simult" check)
        aEdges =
            [(uUse, uUse', ss) | rMax /= 0,
                ((uUse, (_, rs, _)), (uUse', (_, rs', _))) <- allPairs uUses,
                differentArgs uUse uUse' || hasSideEffects uUse,
                let ss = simult rs rs', not $ null ss]

        simult rs rs' = [ActionOf (r,r') | r <- rs, r' <- rs', areSimult r r']

        -- edges for uses in rule predicates
        -- XXX we currently assume that predicates must always occur
        -- XXX but with urgency we can be smarter (a predicate's use may
        -- XXX be exclusive with the execution of the action of a more
        -- XXX more urgent rule)
        pEdges = concat [[(uUse, uUse', ss), (uUse', uUse, ss)] | rMax /= 0,
                             (uUse, (prs, _, _)) <- uUses, not (null prs),
                             (uUse', (prs', ars', _)) <- uUses,
                             differentArgs uUse uUse',
                             let ss = [PredicateOf (p, r) |
                                           p <- prs, r <- prs'++ars']]

        -- edges for instantiations
        -- (like rule predicates, the must always occur)
        iEdges = concat [[(uUse, uUse', ss), (uUse', uUse, ss)] | rMax /= 0,
                             (uUse, (_, _, irs)) <- uUses, not (null irs),
                             (uUse', (prs', ars', irs')) <- uUses,
                             differentArgs uUse uUse',
                             let ss = [InstanceOf (p, r) |
                                           p <- irs, r <- prs'++ars'++irs']]
    in
        foldl G.addEdge gVertices (iEdges ++ pEdges ++ aEdges)


-- ==============================
-- Function: verifySC

{-
verifySC g = mapM_ err [(v,v',r) | (v,ns) <- G.toList g,
                                   (v', us) <- ns,
                                   ActionOf (r,r') <- us,
                                   r == r']
    where err bad@(u,u',r) = EMError (getIdPosition r, EGeneric (emsg bad))
          emsg (u,u',r) = "Rule `" ++ ppString r ++
                          "' uses an SC method twice: `" ++
                          ppString u ++ "' and `" ++ ppString u' ++ "'"
-}


-- ==============================
-- Error messages

errDropEdges :: MethodId -> Integer -> b -> UUGraph -> ErrorMonad a
errDropEdges mId rMax _ g = EMError [eResources mId rMax g]

eResources :: MethodId -> Integer -> UUGraph -> EMsg
eResources mId rMax g =
    (getMIdPosition mId,
     EResources (ppString mId) rMax
         (map (\u -> (ppString u, prPosition (getUUPos u))) (G.vertices g)))

-- XXX It would be nice if EArbitrate had position info
eArbitrate :: Id -> (RuleId, RuleId) -> EMsg
eArbitrate moduleId (r,r') =
    (getPosition moduleId,
     EArbitrate (pfpString moduleId) [ppString r, ppString r'])


-- ==============================
-- Function: simpleDropEdges

simpleDropEdges :: Id -> (RuleId -> RuleId -> Bool) ->
                   (MethodId, [(UniqueUse, MethodUsers)]) ->
                   Integer -> StkL -> UUGraph -> ErrorMonad (StkL, UUGraph)
simpleDropEdges moduleId areSimult (mId,uses) rMax st g =
    if null droppable || any sameRule rs
    then errDropEdges mId rMax st g
    else EMWarning warn (st',g')
    -- Dropping an empty edge would rebuild the same graph indefinitely.
    where droppable = [map fromActionOf w
                       | v <- G.vertices g, v' <- G.neighbors g v,
                       w@(_:_) <- maybeToList (G.lookup (v,v') g),
                       all isActionOf w]
          rs = case droppable of
               (xs:_) -> xs
               _      -> internalError "simpleDropEdges: nothing to drop!"
          sameRule (r,r') = r == r'
          uses' = [u | u@(uu, _) <- uses, uu `elem` G.vertices g]
          st' = [Edge (r,r',mId) | (r,r') <- rs] ++ st

          allDrops = [(r,r') | Edge (r,r',_) <- st] ++ rs
          allDropsSet = S.fromList $ map ordPair allDrops
          areSimult' r r' = (not (ordPair (r,r') `S.member` allDropsSet))
                            && areSimult r r'
          g'  = uuGraph areSimult' uses' rMax
          fromActionOf (ActionOf x) = x
          fromActionOf _ = internalError "fromActionOf"
          isActionOf (ActionOf _) = True
          isActionOf _            = False
          warn = (eResources mId rMax g) : (map (eArbitrate moduleId) allDrops)


-- ==============================
-- Function: color

color :: Integer -> (StkL -> UUGraph -> ErrorMonad (StkL, UUGraph)) ->
         UUGraph -> ErrorMonad (M.Map UniqueUse Integer, [RRM])
color rMax dropEdges g
    | rMax > 0 = colorFw rMax dropEdges [] g >>= colorBk [1..rMax] M.empty []
    | otherwise = return (M.fromList [(v,1) | v <- G.vertices g], [])


-- forward pass: generate stack of colorable vertices and dropped edges
colorFw :: Integer -> (StkL -> UUGraph -> ErrorMonad (StkL, UUGraph)) ->
           StkL -> UUGraph -> ErrorMonad StkL
colorFw rMax dropEdges st g
    | G.null g = return st
    | otherwise =
        case partition (colorable rMax g) (G.vertices g) of
            (cv:_, _) -> colorFw rMax dropEdges
                             (Vertex (cv, G.neighbors g cv) : st)
                             (G.deleteVertex g cv)
            (_, _) -> dropEdges st g >>= (uncurry $ colorFw rMax dropEdges)


-- backward pass: pick up vertices and color them
colorBk :: [Integer] -> M.Map UniqueUse Integer -> [RRM] -> StkL ->
           ErrorMonad (M.Map UniqueUse Integer, [RRM])
colorBk _  cs es [] = return (cs,es)
colorBk rMaxL cs es (Vertex vns@(v,_) : vs) =
    -- We don't need to worry about keys conflicting as we build the
    -- map because the keys are the distinct vertices of the GraphMap.
    colorBk rMaxL (M.insert v (pickColor rMaxL cs vns) cs) es vs
-- XXX try to reintroduce edges
colorBk rMaxL cs es (Edge e : vs) = colorBk rMaxL cs (e:es) vs


colorable :: Integer -> UUGraph -> UniqueUse -> Bool
colorable rMax g v =
    (toInteger $ foldr1 max $ map length $ G.ncc $
        G.filterVertices g (`elem` v:G.neighbors g v)) <= rMax


pickColor :: [Integer] -> M.Map UniqueUse Integer -> (a, [UniqueUse]) -> Integer
pickColor rMaxL cs (_,ns) =
    case rMaxL \\ [lookupRes n cs | n <- ns] of
        (r:_) -> r
        _     -> internalError ("pickColor\ncolors:" ++ ppReadable cs ++
                                "available:" ++ ppReadable rMaxL)


-- ==============================
-- Utility functions

lookupRes :: (Ord a, PPrint a, PPrint b) => a -> M.Map a b -> b
-- return y s.t. (r,y) `elem` rs  or  die
lookupRes r rs = case M.lookup r rs of
                 (Just x) -> x
                 Nothing  -> internalError $ "RSchedule: phantom resources" ++ ppReadable r ++ ppReadable rs

-- ==============================
