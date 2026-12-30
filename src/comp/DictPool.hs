module DictPool(
    disableDictPool,
    traceDictPool,
    PK,
    KeyTable,
    emptyKeyTable,
    keyTableChanged,
    internGroundType,
    internExpandedType,
    OutSpec(..),
    PoolKey(..),
    KeyInfo(..),
    mkPoolKey,
    outRank,
    GoalSum,
    goalsClear,
    RecEv(..),
    Summary(..),
    emptySummary,
    summarize,
    RecBind(..),
    RecStep(..),
    Entry(..),
    KeyState(..),
    Cnt(..),
    permanentCnts,
    noRecTries,
    refuseLimit,
    DictPool(..),
    initDictPool,
    bumpCnt,
    formatPoolStats,
    extractClosure
  ) where

import Control.Monad(foldM)
import Data.List(foldl', sortBy)
import Data.Maybe(fromMaybe)
import qualified Data.IntMap.Strict as IM
import qualified Data.IntSet as IS
import qualified Data.Map.Strict as M
import qualified Data.Set as S

import CSyntax(CExpr(..), CLiteral(..))
import CType(Kind(..), TISort(..), TyCon(..),
             TyVar(..), Type(..), isGeneratedTVar,
             typeCanonId, typeclassId)
import FStringCompat(FString)
import IOUtil(progArgs)
import Id(Id, IdProp(..), getIdBase, getIdQual, hasIdProp, isUnqualId)
import Literal(Literal(..))
import PFPrint(pfpString)
import Pred(Class(..), Pred(..), expandSyn)
import SolvedBinds(ShallowItem(..), SolvedBinds, sbsHasIncoh, sbsHasRec,
                   shallowPoolItems)
import Subst(Types(..))
import TypeOps(isPrimTFunName)

disableDictPool :: Bool
disableDictPool = "-no-tc-dict-pool" `elem` progArgs

traceDictPool :: Bool
traceDictPool = "-trace-tc-dict-pool" `elem` progArgs

classBase :: Class -> FString
classBase c = getIdBase (typeclassId (name c))

-- Canonical integer key for a normal ground Type within one package's
-- DictPool.  Two normal ground types receive equal PK values if and only
-- if CType's (==) equates them: qualified non-synonym non-ATF non-primTFun
-- TyCons compare by (qual, base, kind), TyNum by Integer, TyStr by FString,
-- and TAp inductively by its two children's PKs.
newtype PK = PK Int
  deriving (Eq, Ord, Show)

data KeyNode
  = KTCon !FString !FString !Kind
  | KTNum !Integer
  | KTStr !FString
  | KTAp !PK !PK
  deriving (Eq, Ord)

-- ktCanon maps CType.typeCanonId (>= 0) to rawPk (>= 0 for a synonym-free
-- normal ground type, -1 for an expanded canonical node that cannot be
-- keyed), avoiding repeated traversals of large shared CType DAGs.
data KeyTable = KeyTable !Int !Int !(M.Map KeyNode PK) !(IM.IntMap Int)

emptyKeyTable :: KeyTable
emptyKeyTable = KeyTable 0 0 M.empty IM.empty

keyTableChanged :: KeyTable -> KeyTable -> Bool
keyTableChanged (KeyTable n1 c1 _ _) (KeyTable n2 c2 _ _) =
  n1 /= n2 || c1 /= c2

internNode :: KeyNode -> KeyTable -> (PK, KeyTable)
internNode node kt@(KeyTable next csz mp cmp) =
  case M.lookup node mp of
    Just pk -> (pk, kt)
    Nothing ->
      let pk = PK next
          next' = next + 1
          mp' = M.insert node pk mp
      in  pk `seq` next' `seq` mp' `seq` (pk, KeyTable next' csz mp' cmp)

insertCanon :: Int -> Int -> KeyTable -> KeyTable
insertCanon cid val kt@(KeyTable next csz mp cmp)
  | cid < 0   = kt
  | otherwise =
      case IM.lookup cid cmp of
        Just _  -> kt
        Nothing ->
          let csz' = csz + 1
              cmp' = IM.insert cid val cmp
          in  csz' `seq` cmp' `seq` KeyTable next csz' mp cmp'

isSynOrATF :: TISort -> Bool
isSynOrATF (TItype {}) = True
isSynOrATF (TIatf {})  = True
isSynOrATF _           = False

-- Intern a type when its synonym expansion is normal ground.
-- Any canonical node already recorded with rawPk >= 0 in ktCanon was
-- previously verified synonym-free, so expandSyn is skipped in O(log C).
internGroundType :: Type -> KeyTable -> Maybe (PK, KeyTable)
internGroundType t0 kt0@(KeyTable _ _ _ cmp)
  | cid0 >= 0
  , Just rawPk <- IM.lookup cid0 cmp
  , rawPk >= 0 = Just (PK rawPk, kt0)
  | otherwise = internExpandedType (expandSyn t0) kt0
  where cid0 = typeCanonId t0

-- The same for a type that the caller has already expanded.
internExpandedType :: Type -> KeyTable -> Maybe (PK, KeyTable)
internExpandedType t0 kt0 =
  case internExpandedType' t0 kt0 of
    (Just pk, kt1) -> Just (pk, kt1)
    (Nothing, _)   -> Nothing

internExpandedType' :: Type -> KeyTable -> (Maybe PK, KeyTable)
internExpandedType' t kt@(KeyTable _ _ _ cmp) =
  let cid = typeCanonId t
  in  if cid >= 0
      then case IM.lookup cid cmp of
             Just rawPk
               | rawPk >= 0 -> (Just (PK rawPk), kt)
               | otherwise  -> (Nothing, kt)
             Nothing ->
               let (mpk, kt1) = step t kt
                   val = case mpk of { Just (PK r) -> r; Nothing -> -1 }
               in  (mpk, insertCanon cid val kt1)
      else step t kt
  where
    step (TCon tc) k =
      case tc of
        TyCon i (Just kd) sort
          | not (isUnqualId i) && not (isSynOrATF sort) && not (isPrimTFunName i) ->
              let (pk, k') = internNode (KTCon (getIdQual i) (getIdBase i) kd) k
              in  (Just pk, k')
        TyNum n _ ->
          let (pk, k') = internNode (KTNum n) k
          in  (Just pk, k')
        TyStr s _ ->
          let (pk, k') = internNode (KTStr s) k
          in  (Just pk, k')
        _ -> (Nothing, k)
    step (TAp f a) k =
      case internExpandedType' f k of
        (Nothing, k1) -> (Nothing, k1)
        (Just kf, k1) ->
          case internExpandedType' a k1 of
            (Nothing, k2) -> (Nothing, k2)
            (Just ka, k2) ->
              let (pk, k3) = internNode (KTAp kf ka) k2
              in  (Just pk, k3)
    step _ k = (Nothing, k)

-- Specification of a determined output column in a PoolKey: either a
-- normal ground type key or the first-occurrence rank of an unbound
-- generated unification variable.
data OutSpec
  = OutGround !PK
  | OutVar !Int
  deriving (Eq, Ord, Show)

data PoolKey = PoolKey {
    pkClassQual  :: !FString,
    pkClassBase  :: !FString,
    pkRowIdx     :: !Int,
    pkAllowIncoh :: !Bool,
    pkHasDVS     :: !Bool,
    pkInKeys     :: ![PK],
    pkOutSpecs   :: ![OutSpec]
  } deriving (Eq, Ord, Show)

data KeyInfo = KeyInfo {
    kiKey     :: !PoolKey,
    kiOutVars :: ![TyVar],
    kiTable   :: !KeyTable
  }

-- Build a PoolKey for a predicate IsIn c ts given bound variables and dvs.
-- Selects the first functional-dependency row whose input (False) columns
-- are all normal ground and whose output (True) columns are each either
-- normal ground or a generated unification variable absent from bound_tyvars
-- and dvs.
mkPoolKey :: KeyTable -> Bool -> [TyVar] -> Maybe [TyVar] -> Class -> [Type]
          -> Either Cnt KeyInfo
mkPoolKey kt0 ai bound_tyvars dvs c ts
  | isUnqualId cid = Left CSkipNotNormal
  | otherwise = tryRows kt0 (zip [0 :: Int ..] (funDeps c))
  where
    cid = typeclassId (name c)
    bvs_set = S.fromList bound_tyvars
    dvs_set = S.fromList (fromMaybe [] dvs)
    validOutVar v =
      isGeneratedTVar v &&
      v `S.notMember` bvs_set &&
      v `S.notMember` dvs_set

    tryRows _ [] = Left CSkipNoRow
    tryRows kt ((rowIdx, bs) : rest) =
      case buildRow kt [] [] [] (zip bs ts) of
        Just (kt', revIns, revOuts, revVars) ->
          let key = PoolKey {
                  pkClassQual  = getIdQual cid,
                  pkClassBase  = getIdBase cid,
                  pkRowIdx     = rowIdx,
                  pkAllowIncoh = ai,
                  pkHasDVS     = case dvs of { Just _ -> True; Nothing -> False },
                  pkInKeys     = reverse revIns,
                  pkOutSpecs   = reverse revOuts
                }
          in  Right (KeyInfo key (reverse revVars) kt')
        Nothing -> tryRows kt rest

    buildRow kt revIns revOuts revVars [] =
      Just (kt, revIns, revOuts, revVars)
    buildRow kt revIns revOuts revVars ((False, t) : cols) =
      case internGroundType t kt of
        Just (pk, kt') -> buildRow kt' (pk : revIns) revOuts revVars cols
        Nothing        -> Nothing
    buildRow kt revIns revOuts revVars ((True, t0) : cols) =
      let t = case t0 of { TVar _ -> t0; _ -> expandSyn t0 }
      in  case t of
            TVar v
              | validOutVar v ->
                  let (rk, revVars') = rankVar v revVars
                  in  buildRow kt revIns (OutVar rk : revOuts) revVars' cols
              | otherwise -> Nothing
            _ ->
              case internExpandedType t kt of
                Just (pk, kt') ->
                  buildRow kt' revIns (OutGround pk : revOuts) revVars cols
                Nothing -> Nothing

    rankVar v revVars =
      case findRank 0 (reverse revVars) of
        Just idx -> (idx, revVars)
        Nothing  -> (length revVars, v : revVars)
      where
        findRank _ [] = Nothing
        findRank k (u : us)
          | u == v    = Just k
          | otherwise = findRank (k + 1) us

-- Per distinct output variable, in first-occurrence order, the rank of its
-- variable number among theirs.
outRank :: KeyInfo -> [Int]
outRank ki = [ length [ m | m <- ns, m < n ] | n <- ns ]
  where ns = [ n | TyVar _ n _ <- kiOutVars ki ]

-- Summary of nested goals visited during a recorded solve, used by
-- goalsClear to verify that no in-scope given, explicit predicate, or
-- outer stack entry at the hit site could intercept any nested goal or
-- alter a Commitment check.
data RowGoalInfo = RowGoalInfo {
    rgKeys    :: !(S.Set [PK]),
    rgUnknown :: !Bool
  }

data ClassGoalInfo = ClassGoalInfo {
    cgRows    :: !(IM.IntMap RowGoalInfo),
    cgPartial :: !Bool
  }

type GoalSum = M.Map (FString, FString) ClassGoalInfo

-- Rigid bound tyvars (getBoundTVs) are fixed skolems within a top-level
-- definition (where dictionary bindings are emitted) and TIMonad resets
-- them between definitions, so they never unify with ground types and are
-- safe to classify alongside unification variables here and in GVKVar.
data GoalArgKey
  = GAKKey !PK
  | GAKVar
  | GAKUnkeyed

isGAKUnkeyed :: GoalArgKey -> Bool
isGAKUnkeyed GAKUnkeyed = True
isGAKUnkeyed _          = False

isGAKVar :: GoalArgKey -> Bool
isGAKVar GAKVar = True
isGAKVar _      = False

internGoalArg :: KeyTable -> Type -> (GoalArgKey, KeyTable)
internGoalArg kt0@(KeyTable _ _ _ cmp0) t0
  | cid0 >= 0
  , Just rawPk <- IM.lookup cid0 cmp0
  , rawPk >= 0 = (GAKKey (PK rawPk), kt0)
  | otherwise = go kt0 (expandSyn t0)
  where
    cid0 = typeCanonId t0
    go kt (TVar _) = (GAKVar, kt)
    go kt t
      | typeCanonId t >= 0 =
          case internExpandedType' t kt of
            (Just pk, kt') -> (GAKKey pk, kt')
            (Nothing, kt') -> (GAKUnkeyed, kt')
    go kt (TCon tc) =
      case tc of
        TyCon i (Just k) sort
          | not (isUnqualId i) && not (isSynOrATF sort) && not (isPrimTFunName i) ->
              let (pk, kt') = internNode (KTCon (getIdQual i) (getIdBase i) k) kt
              in  (GAKKey pk, kt')
        TyNum n _ ->
          let (pk, kt') = internNode (KTNum n) kt
          in  (GAKKey pk, kt')
        TyStr s _ ->
          let (pk, kt') = internNode (KTStr s) kt
          in  (GAKKey pk, kt')
        _ -> (GAKUnkeyed, kt)
    go kt (TAp f a) =
      let (gf, kt1) = go kt f
          (ga, kt2) = go kt1 a
      in  case (gf, ga) of
            (GAKUnkeyed, _) -> (GAKUnkeyed, kt2)
            (_, GAKUnkeyed) -> (GAKUnkeyed, kt2)
            (GAKVar, _)     -> (GAKVar, kt2)
            (_, GAKVar)     -> (GAKVar, kt2)
            (GAKKey kf, GAKKey ka) ->
              let (pk, kt3) = internNode (KTAp kf ka) kt2
              in  (GAKKey pk, kt3)
    go kt _ = (GAKUnkeyed, kt)

mergeRowGoal :: RowGoalInfo -> RowGoalInfo -> RowGoalInfo
mergeRowGoal (RowGoalInfo s1 u1) (RowGoalInfo s2 u2) =
  RowGoalInfo (S.union s1 s2) (u1 || u2)

mergeClassGoal :: ClassGoalInfo -> ClassGoalInfo -> ClassGoalInfo
mergeClassGoal (ClassGoalInfo r1 p1) (ClassGoalInfo r2 p2) =
  ClassGoalInfo (IM.unionWith mergeRowGoal r1 r2) (p1 || p2)

mergeGoalSum :: GoalSum -> GoalSum -> GoalSum
mergeGoalSum = M.unionWith mergeClassGoal

addGoalToSum :: Class -> [GoalArgKey] -> GoalSum -> Maybe GoalSum
addGoalToSum gc gaks gs
  | isUnqualId cid = Nothing
  | otherwise =
      -- Construction invariant: zip [0..] pairs distinct row indices.
      let rows = IM.fromList
                   [ (r, mkRow und)
                   | (r, bs) <- zip [0 :: Int ..] (funDeps gc),
                     let und = [ k | (False, k) <- zip bs gaks ] ]
          cgi = ClassGoalInfo { cgRows = rows, cgPartial = False }
      in  Just (M.insertWith mergeClassGoal (getIdQual cid, getIdBase cid) cgi gs)
  where
    cid = typeclassId (name gc)
    mkRow und
      | any isGAKUnkeyed und = RowGoalInfo S.empty True
      | any isGAKVar und     = RowGoalInfo S.empty False
      | otherwise            = RowGoalInfo (S.singleton [ pk | GAKKey pk <- und ]) False

addPartialClass :: Class -> GoalSum -> Maybe GoalSum
addPartialClass gc gs
  | isUnqualId cid = Nothing
  | otherwise =
      let cgi = ClassGoalInfo { cgRows = IM.empty, cgPartial = True }
      in  Just (M.insertWith mergeClassGoal (getIdQual cid, getIdBase cid) cgi gs)
  where cid = typeclassId (name gc)

-- Read-only classification of a given/stack predicate argument against
-- the KeyTable.  A normal ground type absent from the KeyTable receives
-- GVKFreshGround, which witnesses inequality against every PK in the table.
data GivenArgKey
  = GVKKey !PK
  | GVKFreshGround
  | GVKVar
  | GVKUnkeyed

isGVKVar :: GivenArgKey -> Bool
isGVKVar GVKVar = True
isGVKVar _      = False

isGVKGround :: GivenArgKey -> Bool
isGVKGround (GVKKey _)     = True
isGVKGround GVKFreshGround = True
isGVKGround _              = False

isGVKFreshGround :: GivenArgKey -> Bool
isGVKFreshGround GVKFreshGround = True
isGVKFreshGround _              = False

classifyGivenArg :: KeyTable -> Type -> GivenArgKey
classifyGivenArg (KeyTable _ _ mp cmp) t0
  | cid0 >= 0
  , Just rawPk <- IM.lookup cid0 cmp
  , rawPk >= 0 = GVKKey (PK rawPk)
  | otherwise = go (expandSyn t0)
  where
    cid0 = typeCanonId t0
    go (TVar _) = GVKVar
    go t
      | let cid = typeCanonId t, cid >= 0
      , Just rawPk <- IM.lookup cid cmp =
          if rawPk >= 0 then GVKKey (PK rawPk) else GVKUnkeyed
    go (TCon tc) =
      case tc of
        TyCon i (Just k) sort
          | not (isUnqualId i) && not (isSynOrATF sort) && not (isPrimTFunName i) ->
              case M.lookup (KTCon (getIdQual i) (getIdBase i) k) mp of
                Just pk -> GVKKey pk
                Nothing -> GVKFreshGround
        TyNum n _ ->
          case M.lookup (KTNum n) mp of
            Just pk -> GVKKey pk
            Nothing -> GVKFreshGround
        TyStr s _ ->
          case M.lookup (KTStr s) mp of
            Just pk -> GVKKey pk
            Nothing -> GVKFreshGround
        _ -> GVKUnkeyed
    go (TAp f a) =
      case (go f, go a) of
        (GVKUnkeyed, _) -> GVKUnkeyed
        (_, GVKUnkeyed) -> GVKUnkeyed
        (GVKVar, _)     -> GVKVar
        (_, GVKVar)     -> GVKVar
        (GVKKey kf, GVKKey ka) ->
          case M.lookup (KTAp kf ka) mp of
            Just pk -> GVKKey pk
            Nothing -> GVKFreshGround
        (GVKFreshGround, _) -> GVKFreshGround
        (_, GVKFreshGround) -> GVKFreshGround
    go _ = GVKUnkeyed

-- Check that no predicate in a given or stack list could answer a goal
-- of the recorded derivation (including its child entries), and that none
-- mentions an output variable of the lookup.  Prunes by eGoalClasses and
-- visits each reachable child Entry at most once.
goalsClear :: KeyTable -> IM.IntMap Entry -> Entry -> [TyVar] -> [Pred] -> Bool
goalsClear kt entries rootEntry outVars preds
  | S.null (eGoalClasses rootEntry) = True
  | otherwise = all predClear preds
  where
    outSet = S.fromList outVars
    varOK v = v `S.notMember` outSet

    predClear p@(IsIn c ts)
      | isUnqualId cid = False
      | not (S.member cBase (eGoalClasses rootEntry)) = True
      | otherwise =
          let qKey = (getIdQual cid, cBase)
              pVarsOK = null outVars || all varOK (tv p)
              gks = map (classifyGivenArg kt) ts
              bss = funDeps c
              cgiClear cgi
                | cgPartial cgi = False
                | not pVarsOK   = False
                | otherwise     = all (rowClear bss gks) (IM.toList (cgRows cgi))
              walk _ [] = True
              walk vis (cur : rest) =
                all cgiClear (M.lookup qKey (eOwnGoals cur)) &&
                let (vis', nexts) = foldl' (pushChild cBase) (vis, rest) (eChildren cur)
                in  walk vis' nexts
          in  walk (IS.singleton (eId rootEntry)) [rootEntry]
      where
        cid   = typeclassId (name c)
        cBase = getIdBase cid

    pushChild cBase acc@(vis, stk) eid
      | IS.member eid vis = acc
      | otherwise =
          case IM.lookup eid entries of
            Just ce | S.member cBase (eGoalClasses ce) ->
              (IS.insert eid vis, ce : stk)
            _ -> (IS.insert eid vis, stk)

    rowClear bss gks (r, rgi) =
      case drop r bss of
        (bs : _) ->
          let und = [ k | (False, k) <- zip bs gks ]
          in  any isGVKVar und ||
              (all isGVKGround und &&
               not (rgUnknown rgi) &&
               (any isGVKFreshGround und ||
                S.notMember [ pk | GVKKey pk <- und ] (rgKeys rgi)))
        [] -> False

-- Events logged inside an active recording window.
data RecEv
  = EvGoal Class [Type]
  | EvPartial Class
  | EvLookfor
  | EvTaintPerm
  | EvPkg Id
  | EvChildEntry {-# UNPACK #-} !Int !(S.Set FString) !(S.Set Id)
  | EvSub Summary

data Summary = Summary {
    smOwnGoals    :: !GoalSum,
    smGoalClasses :: !(S.Set FString),
    smChildren    :: !IS.IntSet,
    smPkgs        :: !(S.Set Id),
    smTaint       :: !Bool,
    smTaintPerm   :: !Bool
  }

emptySummary :: Summary
emptySummary = Summary {
    smOwnGoals    = M.empty,
    smGoalClasses = S.empty,
    smChildren    = IS.empty,
    smPkgs        = S.empty,
    smTaint       = False,
    smTaintPerm   = False
  }

catSummary :: Summary -> Summary -> Summary
catSummary s1 s2 = Summary {
    smOwnGoals    = mergeGoalSum (smOwnGoals s1) (smOwnGoals s2),
    smGoalClasses = S.union (smGoalClasses s1) (smGoalClasses s2),
    smChildren    = IS.union (smChildren s1) (smChildren s2),
    smPkgs        = S.union (smPkgs s1) (smPkgs s2),
    smTaint       = smTaint s1 || smTaint s2,
    smTaintPerm   = smTaintPerm s1 || smTaintPerm s2
  }

summarize :: KeyTable -> [RecEv] -> (Summary, KeyTable)
summarize kt0 evs0 = go emptySummary kt0 evs0
  where
    go sm kt [] = (sm, kt)
    go sm kt (ev : evs) =
      case ev of
        EvTaintPerm ->
          go (sm { smTaint = True, smTaintPerm = True }) kt evs
        EvLookfor ->
          go (sm { smTaint = True }) kt evs
        EvPkg pkg ->
          go (sm { smPkgs = S.insert pkg (smPkgs sm) }) kt evs
        EvGoal gc gts ->
          let (gaks, kt') = internGoalList kt gts
          in  case addGoalToSum gc gaks (smOwnGoals sm) of
                Just gs' ->
                  go (sm { smOwnGoals = gs',
                           smGoalClasses = S.insert (classBase gc) (smGoalClasses sm) })
                     kt' evs
                Nothing ->
                  go (sm { smTaint = True, smTaintPerm = True }) kt' evs
        EvPartial gc ->
          case addPartialClass gc (smOwnGoals sm) of
            Just gs' ->
              go (sm { smOwnGoals = gs',
                       smGoalClasses = S.insert (classBase gc) (smGoalClasses sm) })
                 kt evs
            Nothing ->
              go (sm { smTaint = True, smTaintPerm = True }) kt evs
        EvChildEntry eid cClasses cPkgs ->
          go (sm { smGoalClasses = S.union cClasses (smGoalClasses sm),
                   smChildren    = IS.insert eid (smChildren sm),
                   smPkgs        = S.union cPkgs (smPkgs sm) })
             kt evs
        EvSub sub ->
          go (catSummary sm sub) kt evs

    internGoalList kt [] = ([], kt)
    internGoalList kt (t : ts) =
      let (gak, kt1) = internGoalArg kt t
          (gaks, kt2) = internGoalList kt1 ts
      in  (gak : gaks, kt2)

-- One local dictionary binding of a recorded derivation frame.
data RecBind = RecBind {
    rbId    :: !Id,
    rbClass :: !(Maybe Class),
    rbType  :: !Type,
    rbExpr  :: !CExpr,
    rbDeps  :: ![Id]
  }

-- One step of a compositional Entry: either a local binding of this frame
-- or a reference to a child Entry in dpEntries.  Ordered oldest-first.
data RecStep
  = RSBind !RecBind
  | RSSub !Id !Type !(Maybe Class) {-# UNPACK #-} !Int

data Entry = Entry {
    eId          :: !Int,
    eSteps       :: ![RecStep],
    eRootExpr    :: !CExpr,
    eRootDeps    :: ![Id],
    eOutTypes    :: ![Type],
    eOutRank     :: ![Int],
    eOwnGoals    :: !GoalSum,
    eGoalClasses :: !(S.Set FString),
    eChildren    :: ![Int],
    ePkgs        :: !(S.Set Id),
    eMaxSat      :: !Int,
    eMaxSuper    :: !Int,
    eRefused     :: !Int
  }

-- What the pool knows about a predicate.
data KeyState
  = KEntry !Entry
  | KNoRec !Int !Cnt

-- The counters of the -trace-tc-dict-pool report.
data Cnt
  = CLookup
  | CHit
  | CHitVarOut
  | CMissNoEntry
  | CNumericSkip
  | CSkipNotNormal
  | CSkipNoRow
  | CSkipNoRec
  | CSkipRefused
  | CFallbackDepth
  | CFallbackContext
  | CFallbackRank
  | CFallbackUnify
  | CRecOk
  | CRecOpen
  | CRecNotFull
  | CRecError
  | CRecRecursive
  | CRecIncoherent
  | CRecNonGround
  | CRecUnbound
  | CRecShape
  deriving (Eq, Ord, Show, Enum, Bounded)

permanentCnts :: [Cnt]
permanentCnts =
  [ CRecRecursive, CRecIncoherent, CRecNonGround, CRecShape ]

noRecTries :: Int
noRecTries = 4

refuseLimit :: Int
refuseLimit = 8

data DictPool = DictPool {
    dpPkgName     :: !Id,
    dpNextEntry   :: !Int,
    dpKeyTab      :: !KeyTable,
    dpKeys        :: !(M.Map PoolKey KeyState),
    dpEntries     :: !(IM.IntMap Entry),
    dpCounts      :: !(IM.IntMap Int)
  }

initDictPool :: Id -> DictPool
initDictPool pkgName = DictPool {
    dpPkgName     = pkgName,
    dpNextEntry   = 0,
    dpKeyTab      = emptyKeyTable,
    dpKeys        = M.empty,
    dpEntries     = IM.empty,
    dpCounts      = IM.empty
  }

bumpCnt :: Cnt -> Int -> DictPool -> DictPool
bumpCnt c delta dp =
  dp { dpCounts = IM.insertWith (+) (fromEnum c) delta (dpCounts dp) }

formatPoolStats :: DictPool -> String
formatPoolStats dp =
  "tc dict pool (" ++ pfpString (dpPkgName dp) ++ "): " ++
  unwords [ show c ++ "=" ++ show v
          | c <- [minBound .. maxBound :: Cnt],
            let v = IM.findWithDefault 0 (fromEnum c) (dpCounts dp),
            v > 0 ]

-- Extract the closed, coherent, non-recursive ground derivation rooted at
-- rootId from substitution-applied SolvedBinds, stopping at SBSub child
-- entry boundaries so nested derivations are referenced compositionally
-- in O(1) per child rather than re-flattened.
extractClosure :: KeyTable -> Id -> SolvedBinds
               -> Either Cnt ([RecStep], Type, CExpr, [Id], KeyTable)
extractClosure kt0 rootId sbs0
  | sbsHasIncoh sbs0 = Left CRecIncoherent
  | sbsHasRec sbs0   = Left CRecRecursive
  | otherwise = do
      (kept, ktFinal) <- visit S.empty (M.empty, kt0) rootId
      case M.lookup rootId kept of
        Just (_, RSBind rbRoot) ->
          let others = M.elems (M.delete rootId kept)
              stepsOldestFirst =
                map snd (sortBy (\ (a, _) (b, _) -> compare b a) others)
          in  Right (stepsOldestFirst, rbType rbRoot, rbExpr rbRoot, rbDeps rbRoot, ktFinal)
        _ -> Left CRecShape
  where
    itemId (ShallowBind (i, _, _) _ _) = i
    itemId (ShallowSub _ rid _ _)      = rid

    itemMap = M.fromList
                [ (itemId it, (pos, it))
                | (pos, it) <- zip [0 :: Int ..] (shallowPoolItems sbs0) ]

    visit above (kept, kt) i
      | M.member i kept           = Right (kept, kt)
      | hasIdProp i IdPIncoherent = Left CRecIncoherent
      | i `S.member` above        = Left CRecRecursive
      | otherwise =
          case M.lookup i itemMap of
            Nothing
              | i == rootId -> Left CRecShape
              | otherwise   -> Left CRecUnbound
            Just (pos, ShallowSub eid rid rty rcls)
              | i == rootId -> Left CRecShape
              | otherwise -> do
                  kt1 <- groundType kt rty
                  Right (M.insert i (pos, RSSub rid rty rcls eid) kept, kt1)
            Just (pos, ShallowBind (_, ty, e) fv cls) -> do
              kt1 <- groundType kt ty
              kt2 <- checkDictExpr kt1 e
              let deps = [ v | v <- S.toList fv, isUnqualId v ]
              (kept1, kt3) <- foldM (visit (S.insert i above)) (kept, kt2) deps
              let rb = RecBind { rbId = i, rbClass = cls, rbType = ty,
                                 rbExpr = e, rbDeps = deps }
              Right (M.insert i (pos, RSBind rb) kept1, kt3)

    groundType kt ty =
      case internGroundType ty kt of
        Just (_, kt') -> Right kt'
        Nothing       -> Left CRecNonGround

    checkDictExpr kt e0 =
      case e0 of
        CVar i
          | hasIdProp i IdPIncoherent -> Left CRecIncoherent
          | otherwise -> Right kt
        CApply f args -> foldM checkDictExpr kt (f : args)
        CTApply f ts -> do
          kt1 <- foldM groundType kt ts
          checkDictExpr kt1 f
        CStructT ct fields -> do
          kt1 <- groundType kt ct
          foldM (\k (_, fe) -> checkDictExpr k fe) kt1 fields
        CSelectT ti _
          | isUnqualId ti -> Left CRecNonGround
          | otherwise     -> Right kt
        CLitT ct (CLiteral _ lit) -> do
          kt1 <- groundType kt ct
          case lit of
            LPosition -> Left CRecShape
            _         -> Right kt1
        CConT ti ci args
          | isUnqualId ti || isUnqualId ci -> Left CRecNonGround
          | otherwise -> foldM checkDictExpr kt args
        _ -> Left CRecShape
