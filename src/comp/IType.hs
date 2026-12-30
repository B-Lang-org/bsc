{-# LANGUAGE CPP #-}
{-# LANGUAGE PatternSynonyms #-}

module IType(
  IType(ITVar, ITCon, ITNum, ITStr, ITAp, ITForAll)
  ,IKind(..)
  ,itArrow
  ,mkNumConT
  ,iTypeNodeId
  ,iTypeAtfFree
  ,iTypeTFunFree
  ,iTypeGroundKind
  ,sameITypeNode
  ,fTVars
  ,VarSet
  ,fTVarSet
  ,vsEmpty, vsSingleton, vsUnion, vsInsert, vsDelete, vsMember, vsNull
  ,ftvCacheEnabled
  ,iToCT
  ,iToCK
   )
    where

#if defined(__GLASGOW_HASKELL__) && (__GLASGOW_HASKELL__ >= 804)
import Prelude hiding ((<>))
#endif

import qualified Data.Map.Strict as M
import qualified Data.IntMap.Strict as IM
import Data.Bits(shiftL, (.|.), (.&.), finiteBitSize)
import Data.Word(Word8)
import qualified Data.Set as S
import Data.IORef(IORef, newIORef, readIORef, atomicModifyIORef')
import Data.Maybe(isJust, fromJust)
import System.IO.Unsafe(unsafePerformIO)
#if defined(DO_INTERNAL_CHECKS)
import GHC.Exts.Heap(Box, asBox, getBoxedClosureData,
                     GenClosure(..), allClosures)
import Id(getIdString)
#endif

import ErrorUtil(internalError)
import IOUtil(progArgs)
import Id(Id, getIdBase, getIdQual, setIdPosition, setIdProps, setIdQual)
import PreIds(idArrow, idId, idTNumToStr)
import TypeOps(isPrimTFunName, opNumT, opStrT)
import CType(Type(..), CType, TyCon(..), TyVar(..), Kind(..),
             TISort(..), StructSubType(..),
             cTApplys, cTVar, cTCon, cTNum, cTStr)
import Pragma(IfcPragma(..))
import StdPrel(tiArrow)
import Eval(NFData(..), rnf2, deepseq)
import PPrint
import PFPrint
import Position(noPosition)
import Util(itos)
import FStringCompat(FString, mkNumFString, fstringId)
import PreStrings(fsEmpty)

-- ==============================
-- IKind, IType

-- Arrow kinds nest to the right (matching Kind's Kfun and IConv.iConvK),
-- so backticked IKFun chains must associate to the right.  Without this
-- declaration the default infixl 9 silently built left-nested (wrong)
-- kinds; tconcheck caught exactly that in itPrimPair.
infixr 8 `IKFun`

data IKind
        = IKStar
        | IKNum
        | IKStr
        | IKFun IKind IKind
        deriving (Eq, Ord, Show)

-- ITypes are hash-consed: the two interior constructors carry a unique
-- assigned by a global intern table, so structurally equal interior
-- nodes are one shared heap object.  The real constructors ITForAll_
-- and ITAp_ are private to this module; construction goes through the
-- smart constructors behind the bidirectional pattern synonyms below,
-- so every other module reads and writes the six historical
-- constructor names unchanged.
--
-- The uniques are arrival-order identifiers.  They must never influence
-- anything observable (ordering, printing, serialization); they may
-- only be used for pointer-style equality (same unique => same node).
--
-- Interior nodes also cache their free type variables (a VarSet) in a
-- strict field computed at construction.  Since the intern table is
-- immortal, a lazy field would be a permanent thunk; the eager cost
-- is near zero because set union and delete return an existing set by
-- pointer when one side is empty or the element is absent, and ground
-- types all share the one vsEmpty.  The field is metadata only: it
-- never serializes, never prints, and never participates in
-- comparison or intern keys.
-- Interior nodes also carry a strict two-bit summary (bit 0: no
-- TIatf; bit 1: neither TIatf nor primitive type function) and a lazy
-- ground-kind field read only by ISyntaxCheck.
data IType
        = ITForAll_ {-# UNPACK #-} !Int !VarSet {-# UNPACK #-} !Word8 (Maybe IKind) !Id !IKind !IType
        | ITAp_ {-# UNPACK #-} !Int !VarSet {-# UNPACK #-} !Word8 (Maybe IKind) !IType !IType
        | ITVar_ !Id
        | ITCon_ {-# UNPACK #-} !Int !Id !IKind !TISort
        | ITNum !Integer
        | ITStr !FString

pattern ITForAll :: Id -> IKind -> IType -> IType
pattern ITForAll i k t <- ITForAll_ _ _ _ _ i k t
  where ITForAll i k t = mkITForAll i k t

pattern ITAp :: IType -> IType -> IType
pattern ITAp f a <- ITAp_ _ _ _ _ f a
  where ITAp f a = mkITAp f a

-- The Id-carrying leaves are sealed the same way: construction goes
-- through normalizing smart constructors (Ids embedded in types carry
-- no positions and no props -- see the normalization section below),
-- so "stripped on entry" is enforced by the module boundary, not by
-- convention.
pattern ITVar :: Id -> IType
pattern ITVar i <- ITVar_ i
  where ITVar i = mkITVar i

pattern ITCon :: Id -> IKind -> TISort -> IType
pattern ITCon i k s <- ITCon_ _ i k s
  where ITCon i k s = mkITCon i k s

{-# COMPLETE ITForAll, ITAp, ITVar, ITCon, ITNum, ITStr #-}

-- --------------------------------
-- Free type variable sets

-- The set representation used for the cached free-variable metadata
-- and for substitution-domain checks.  Kept behind a small API so the
-- representation can be specialized in one place.
type VarSet = S.Set Id

vsEmpty :: VarSet
vsEmpty = S.empty

-- Canonicalization table for the free-variable sets stored on
-- interned nodes.  The node table is immortal, so it amplifies every
-- duplicate set: canonicalizing by content keeps one copy of each
-- distinct set (thousands of tiny sets like {e,m} otherwise pile up,
-- one per polymorphic node).  Like the node intern table it lives as
-- long as the process and is never emptied: an entry is a set held
-- by an interned node, and those nodes are never dropped either.
-- Keyed by the set itself (Set's Ord is by content), value equal to
-- key.  Id's Ord (base name, then qualifier; positions and props
-- ignored) is the right granularity for that key: the sets never
-- serialize, and their consumers -- membership checks and
-- alpha-conversion avoid-lists (cloneId reads the qualifier and the
-- base name) -- never look at the Id positions or props.
{-# NOINLINE vsCanonTable #-}
vsCanonTable :: IORef (M.Map VarSet VarSet)
vsCanonTable = unsafePerformIO $ newIORef M.empty

{-# NOINLINE vsCanon #-}
vsCanon :: VarSet -> VarSet
vsCanon x = unsafePerformIO $ do
    m0 <- readIORef vsCanonTable
    case M.lookup x m0 of
      Just c  -> return c
      Nothing -> atomicModifyIORef' vsCanonTable go
  where go m = case M.lookup x m of
                 Just c  -> (m, c)
                 Nothing -> (M.insert x x m, x)

-- Union and delete for sets about to be STORED on an interned node.
-- The arms that return one of the given sets stay lookup-free (an
-- empty side, a union that adds nothing to one side, an absent
-- element); those are the hot ground-type paths.  Only a set with
-- new content goes through the table, so every stored set of two or
-- more elements is the table's one object for its content.  A
-- one-element set can be a private copy: the singleton of a variable
-- leaf is built on demand and stored as it is, since sharing it would
-- cost a lookup per node above a variable to save one small object.
vsUnionCanon :: VarSet -> VarSet -> VarSet
vsUnionCanon a b
    | S.null a = b
    | S.null b = a
    | otherwise =
        let u = S.union a b
            n = S.size u
        in  if n == S.size a then a
            else if n == S.size b then b
            else vsCanon u

vsDeleteCanon :: Id -> VarSet -> VarSet
vsDeleteCanon i vs
    | not (S.member i vs) = vs
    | otherwise = let vs' = S.delete i vs
                  in  if S.null vs' then vsEmpty else vsCanon vs'

vsSingleton :: Id -> VarSet
vsSingleton = S.singleton

vsUnion :: VarSet -> VarSet -> VarSet
vsUnion = S.union

vsInsert :: Id -> VarSet -> VarSet
vsInsert = S.insert

vsDelete :: Id -> VarSet -> VarSet
vsDelete = S.delete

vsMember :: Id -> VarSet -> Bool
vsMember = S.member

vsNull :: VarSet -> Bool
vsNull = S.null

-- The free-variable set used by the substitution machinery: interior
-- nodes answer from their cached field, leaves directly.  When the
-- cache is disabled (-hack-no-itype-ftv-cache, see below) the fields
-- hold a shared dummy empty set, so this walks instead; consumers
-- that need correct sets (context free-variable bookkeeping) must go
-- through this function and never read the field directly.
fTVarSet :: IType -> VarSet
fTVarSet t0 | ftvCacheEnabled = cached t0
            | otherwise       = walk t0
  where cached (ITForAll_ _ fvs _ _ _ _ _) = fvs
        cached (ITAp_ _ fvs _ _ _ _) = fvs
        cached l = leaf l
        walk (ITForAll_ _ _ _ _ i _ b) = vsDelete i (walk b)
        walk (ITAp_ _ _ _ _ f a) = walk f `vsUnion` walk a
        walk l = leaf l
        leaf (ITVar i) = vsSingleton i
        leaf _ = vsEmpty

-- Free type variables as a Set Id (the historical interface).
fTVars :: IType -> S.Set Id
fTVars = fTVarSet

-- --------------------------------
-- The intern unique of an interior node (ITAp / ITForAll).  Uniques
-- are process-local, arrival-order identifiers: two types carry the
-- same unique exactly when they are the same interned node.  They are
-- valid only as in-process identity -- notably as writer-local
-- sharing-map keys in BinData -- and must never be serialized or
-- otherwise influence anything observable.
iTypeNodeId :: IType -> Int
iTypeNodeId (ITForAll_ u _ _ _ _ _ _) = u
iTypeNodeId (ITAp_ u _ _ _ _ _) = u
iTypeNodeId t =
    internalError ("IType.iTypeNodeId: not an interior node: " ++ show t)

-- Bit 0: ATF-free (no TIatf).  Bit 1: type-function-free (neither
-- TIatf nor primitive type function).
tfBitATF, tfBitTFun, tfBitsAllFree :: Word8
tfBitATF  = 1
tfBitTFun = 2
tfBitsAllFree = 3

tFlags :: IType -> Word8
tFlags (ITForAll_ _ _ tf _ _ _ _) = tf
tFlags (ITAp_ _ _ tf _ _ _) = tf
tFlags (ITCon_ _ _ _ (TIatf {})) = 0
tFlags (ITCon_ _ i _ _) | isPrimTFunName i || i == idId = tfBitATF
tFlags _ = tfBitsAllFree

iTypeAtfFree :: IType -> Bool
iTypeAtfFree t = (tFlags t .&. tfBitATF) /= 0

iTypeTFunFree :: IType -> Bool
iTypeTFunFree t = (tFlags t .&. tfBitTFun) /= 0

-- True node identity (equal intern uniques), without cmpT's
-- binder-kind skip.  For interior nodes only: False when either side
-- is a leaf.
sameITypeNode :: IType -> IType -> Bool
sameITypeNode (ITAp_ u _ _ _ _ _) (ITAp_ u' _ _ _ _ _) = u == u'
sameITypeNode (ITForAll_ u _ _ _ _ _ _) (ITForAll_ u' _ _ _ _ _ _) = u == u'
sameITypeNode _ _ = False

-- The kind of a ground interior node, computed lazily on first demand
-- by ISyntaxCheck.  Only a node without free type variables carries
-- it: the kind of an open node depends on its binders, so kindNode
-- walks it again for each use under a binder.
iTypeGroundKind :: IType -> Maybe IKind
iTypeGroundKind (ITForAll_ _ _ _ mk _ _ _) = mk
iTypeGroundKind (ITAp_ _ _ _ mk _ _) = mk
iTypeGroundKind _ = Nothing

groundKindOf :: IType -> Maybe IKind
groundKindOf = kindNode M.empty

kindIn :: M.Map Id IKind -> IType -> Maybe IKind
kindIn _ (ITForAll_ _ fvs _ mk _ _ _) | groundNew fvs = mk
kindIn _ (ITAp_ _ fvs _ mk _ _) | groundNew fvs = mk
kindIn r t = kindNode r t

kindNode :: M.Map Id IKind -> IType -> Maybe IKind
kindNode r (ITForAll_ _ _ _ _ i k t) =
    case kindIn (M.insert i k r) t of
      Just kr -> kr `seq` Just (IKFun k kr)
      Nothing -> Nothing
kindNode r (ITAp_ _ _ _ _ f a) =
    case kindIn r f of
      Just (IKFun ka kr) -> case kindIn r a of
                              Just ka' | ka' == ka -> kr `seq` Just kr
                              _ -> Nothing
      _ -> Nothing
kindNode r (ITVar_ i) = M.lookup i r
kindNode _ (ITCon_ _ _ k _) = Just k
kindNode _ (ITNum _) = Just IKNum
kindNode _ (ITStr _) = Just IKStr

-- --------------------------------
-- Id normalization for type embedding
--
-- Ids embedded in ITypes are identity, not provenance: positions and
-- props are stripped on entry through the smart constructors behind
-- the pattern synonyms, so key-equal is byte-equal by construction,
-- representative choice cannot drift .bo output, and no consumer can
-- smuggle per-type data through the Id side-channel.  Per-type data
-- belongs in IType/TISort.  A message that needs a position takes
-- it from a term-side Id (an instance name, a field of an import).

tidyTypeId :: Id -> Id
tidyTypeId i = setIdPosition noPosition (setIdProps i [])

-- Deep normalization of an ITCon payload: every embedded Id loses
-- positions and props, every Position inside a TItype synonym body
-- becomes noPosition, and the payload's ENTITY Ids (constructors,
-- fields, wrapper names -- entities of the tycon's own package) are
-- canonicalized to the owning tycon's qualification.  The first
-- checked library build caught exactly this variance: handwritten
-- constants carry unqualified field Ids ([fst,snd]) where compiled
-- source carries qualified ones ([Prelude::fst,Prelude::snd]) -- the
-- same entity either way.  Local names (PIArgNames dummies) and
-- references to OTHER packages' entities (the TIatf class, tycons
-- inside a synonym body) keep their own qualification.
-- One exception: the member list of a class sort (TIstruct SClass)
-- also names the superclasses, and they are re-qualified to the
-- owner together with the methods.  No reader takes a superclass
-- from that list.
-- Paid once per distinct tycon (tconTable).
tidySort :: FString -> TISort -> TISort
tidySort _ (TItype n t) = TItype n (tidyCT t)
tidySort q (TIdata cs enc) = TIdata (map (ownedId q) cs) enc
tidySort q (TIstruct ss fs) = TIstruct (tidySST q ss) (map (ownedId q) fs)
tidySort _ TIabstract = TIabstract
tidySort _ (TIatf c ps r) = TIatf (tidyTypeId c) ps r

-- an entity of the owning tycon's package: tidied and re-qualified.
-- The owner is always qualified (mkITCon rejects unqualified tycons),
-- so an empty qualifier here is a broken caller.
ownedId :: FString -> Id -> Id
ownedId q i | q == fsEmpty =
                internalError ("IType.ownedId: unqualified owner for " ++
                               show i)
            | otherwise    = setIdQual (tidyTypeId i) q

tidySST :: FString -> StructSubType -> StructSubType
tidySST _ SStruct = SStruct
tidySST _ SClass = SClass
tidySST q (SDataCon i nf) = SDataCon (ownedId q i) nf
tidySST _ (SInterface ps) = SInterface (map tidyIfcP ps)
tidySST q (SPolyWrap a mc f) =
    SPolyWrap (ownedId q a) (fmap (ownedId q) mc) (ownedId q f)

-- Only PIArgNames embeds Ids; the other constructors carry strings.
tidyIfcP :: IfcPragma -> IfcPragma
tidyIfcP (PIArgNames is) = PIArgNames (map tidyTypeId is)
tidyIfcP p = p

tidyCT :: CType -> CType
tidyCT (TVar (TyVar i n k)) = TVar (TyVar (tidyTypeId i) n k)
tidyCT (TCon (TyCon i mk s)) =
    -- a reference to another tycon: its payload entities belong to
    -- ITS package, so canonicalize against its own qualification
    TCon (TyCon (tidyTypeId i) mk (tidySort (getIdQual i) s))
tidyCT (TCon (TyNum n _)) = TCon (TyNum n noPosition)
tidyCT (TCon (TyStr s _)) = TCon (TyStr s noPosition)
tidyCT (TAp f a) = TAp (tidyCT f) (tidyCT a)
tidyCT (TGen _ n) = TGen noPosition n
tidyCT (TDefMonad _) = TDefMonad noPosition

-- The smart constructor behind the ITVar pattern synonym: type
-- variables are local names -- normalized, never interned (no payload
-- to amortize).  A type variable is never qualified, and the intern
-- keys rely on it: TKVar holds the base name only.
mkITVar :: Id -> IType
mkITVar i
    | getIdQual i /= fsEmpty =
        internalError ("IType.mkITVar: qualified type variable: " ++ show i)
    | otherwise =
        let ti = tidyTypeId i
        in  ti `deepseq` assertConstructedNF "mkITVar" (ITVar_ ti)

-- ITCon leaves are interned by qualified name.  Soundness rests on
-- the one-tycon-per-qualified-name invariant (front-end enforced,
-- tconcheck-verified): the qualified Id determines the kind and sort,
-- so a by-name hit may return the canonical node without normalizing
-- the requested payload -- that walk is paid once, at first intern.
-- The table and the intern table below live as long as the process
-- and are never reset.  A Bluetcl session that loads a second,
-- different definition of one qualified name (a recompiled package
-- after "bpackage clear") keeps the kind and sort of the first.
-- To re-instrument hit verification, add a structural verify on hit
-- plus a trace flag; the commit that deleted internSanityOn/structEqT
-- (git log -S internSanityOn) has the removed scaffolding.
data TConTable = TConTable !(M.Map (FString, FString) IType)

{-# NOINLINE tconTable #-}
tconTable :: IORef TConTable
tconTable = unsafePerformIO $ newIORef (TConTable M.empty)

{-# NOINLINE mkITCon #-}
mkITCon :: Id -> IKind -> TISort -> IType
mkITCon i k s
    | getIdQual i == fsEmpty =
        -- Invariant: every ITCon arrives with a qualified Id.  The
        -- front end canonicalizes tycon references against the symbol
        -- table (MakeSymTab.trCType' substitutes ti_qual_id, which is
        -- qualified even for the current package's own decls), so any
        -- unqualified arrival is a synthesis site bypassing that layer
        -- and must be fixed at its origin.  The one such site found --
        -- ISyntaxCheck.atfEqsFromDict building associated-type-function
        -- tycons (e.g. Prelude's Rep) from raw symtab alias keys --
        -- now uses ti_qual_id.  Locating others: temporarily add
        -- HasCallStack to mkITCon and the ITCon pattern signature and
        -- render callStack here.
        internalError ("IType.mkITCon: unqualified tycon " ++
                       show (ITCon_ 0 i k s))
    | otherwise = unsafePerformIO $ do
        let key = (getIdQual i, getIdBase i)
        TConTable m0 <- readIORef tconTable
        case M.lookup key m0 of
          Just t  -> return t
          Nothing -> do
              -- deep NF at construction (once per unique tycon; TISort
              -- can embed a whole CType), so NFData can stop at the
              -- interned node.  The payload is forced before the table
              -- update and the node is checked after it: an exception
              -- raised inside the update function (a broken payload,
              -- the assertion) would be stored in the table and raised
              -- again by every later access.
              let ti = tidyTypeId i
                  ts = tidySort (getIdQual i) s
              t <- ti `deepseq` k `deepseq` ts `deepseq`
                   atomicModifyIORef' tconTable (go key ti ts)
              return $! assertConstructedNF "mkITCon" t
  where
    go key ti ts st@(TConTable m) =
        case M.lookup key m of
          Just t  -> (st, t)
          Nothing -> let t = ITCon_ (M.size m) ti k ts
                     in  (TConTable (M.insert key t m), t)

-- --------------------------------
-- The intern table

-- Intern keys are names and values.  Normalization makes key-equal
-- byte-equal: every Id embedded in an IType is stripped to base and
-- qualifier on entry (no positions, no props -- see the normalization
-- section above), so a leaf's name IS its serialized content.  An
-- ITCon is keyed by its qualified name alone: under the one-tycon-
-- per-qualified-name invariant (front-end enforced, tconcheck-
-- verified) the name determines the kind and sort payload.  An ITVar
-- is keyed by its base name (type variables are local names, never
-- qualified -- see mkITVar); ITNum and ITStr by their values.
--
-- Payload exactness is established once, at first intern: the first
-- construction of a node stores its normalized payload, and every
-- later key-equal request receives that representative.  The static
-- guard is tconcheck (handwritten Prelude tycon payloads match the
-- compiled Prelude).

-- The identity of a child inside an intern key: interned interior
-- nodes are identified by their unique; leaves by their normalized
-- name or value.
data TKey
        = TKNode {-# UNPACK #-} !Int
        | TKCon !FString !FString   -- qualifier, base
        | TKVar !FString            -- base
        | TKNum !Integer
        | TKStr !FString
        deriving (Eq, Ord)

-- Structural key of an interior node.  NKForAll includes the binder
-- kind even though cmpT skips it: interning must never change what a
-- pattern match observes.  The binder Id is normalized before key
-- construction (mkITForAll), so Id's built-in base+qual Eq/Ord
-- compares its full content.
data NodeKey
        = NKAp !TKey !TKey
        | NKForAll !Id !IKind !TKey
        deriving (Eq, Ord)

tKey :: IType -> TKey
tKey (ITForAll_ u _ _ _ _ _ _) = TKNode u
tKey (ITAp_ u _ _ _ _ _)       = TKNode u
tKey (ITCon_ _ i _ _)          = TKCon (getIdQual i) (getIdBase i)
tKey (ITVar_ i)                = TKVar (getIdBase i)
tKey (ITNum n)                 = TKNum n
tKey (ITStr s)                 = TKStr s

data InternTable = InternTable !(IM.IntMap (IM.IntMap IType))
                               !(M.Map NodeKey IType) {-# UNPACK #-} !Int

tCode :: IType -> Int
tCode (ITForAll_ u _ _ _ _ _ _) = tagged 0 u
tCode (ITAp_ u _ _ _ _ _)       = tagged 0 u
tCode (ITCon_ u _ _ _)          = tagged 1 u
tCode (ITVar_ i)                = tagged 2 (fstringId (getIdBase i))
tCode (ITStr s)                 = tagged 3 (fstringId s)
tCode (ITNum n) | n >= 0 && n < toInteger codeLimit = tagged 4 (fromInteger n)
                | otherwise = -1

tagged :: Int -> Int -> Int
tagged tag x | x >= 0 && x < codeLimit = (x `shiftL` 3) .|. tag
             | otherwise = -1

codeLimit :: Int
codeLimit = 1 `shiftL` (finiteBitSize (0 :: Int) - 4)

{-# NOINLINE internTable #-}
internTable :: IORef InternTable
internTable = unsafePerformIO $ newIORef (InternTable IM.empty M.empty 0)

-- The hidden flag -hack-no-itype-ftv-cache (registered with the
-- other progArgs-queried flags in FlagsDecode.traceflags, so the
-- command-line parser accepts it; BSC_OPTIONS reaches progArgs too)
-- disables the free-variable cache and the tSubst pruning that
-- consumes it: interned nodes store one shared empty set in the
-- metadata field and the substitution machinery takes the exact
-- pre-cache code paths (full free-variable walks, original
-- alpha-conversion behavior).  Absent the flag they are enabled (the
-- default).  The switch lets the optimization be measured A/B on any
-- workload with a single binary, and doubles as a diagnostic chicken
-- switch.  Limits of that comparison: the field is present in both
-- states, so its own cost is not measured, and the pruned
-- substitution keeps some quantifier binder names that the full walk
-- renames (see tSubstWith), so .bo files of the two states can
-- differ in those names.  The flag is read once per process: naming
-- it in an options attribute or setting it from Bluetcl is accepted
-- and has no effect.
{-# NOINLINE ftvCacheEnabled #-}
ftvCacheEnabled :: Bool
ftvCacheEnabled = not ("-hack-no-itype-ftv-cache" `elem` progArgs)

groundNew :: VarSet -> Bool
groundNew fvs = ftvCacheEnabled && vsNull fvs

{-# NOINLINE internAp #-}
internAp :: IType -> IType -> IType
internAp f a
  | cf >= 0 && ca >= 0 = unsafePerformIO $ do
    InternTable im0 _ _ <- readIORef internTable
    case IM.lookup cf im0 >>= IM.lookup ca of
      Just t  -> return t
      Nothing -> do
          t <- fvs `seq` tf `seq` atomicModifyIORef' internTable goFast
          return $! assertConstructedNF "internAp" t
  | otherwise = unsafePerformIO $ do
    let key = NKAp (tKey f) (tKey a)
    InternTable _ m0 _ <- readIORef internTable
    case M.lookup key m0 of
      Just t  -> return t
      Nothing -> do
          t <- key `seq` fvs `seq` tf `seq`
               atomicModifyIORef' internTable (go key)
          return $! assertConstructedNF "internAp" t
  where
    cf = tCode f
    ca = tCode a
    -- deep NF at construction (children are already deep by
    -- induction), so NFData can stop at interned nodes.  The set
    -- needs no deepseq: its field is strict, a Set in WHNF holds
    -- evaluated elements, and rnf of an Id stops at WHNF.  A deepseq
    -- would walk the whole set for every new node, also where the
    -- union returned an existing set by pointer.
    -- The key, the set and the flags are evaluated before the table
    -- update and the assertion runs after it, so the update function
    -- forces nothing new: it looks the key up and allocates the node
    -- (see mkITCon).  The flags of a constructor leaf can build the
    -- set of primitive type function names, which interns strings.
    fvs | ftvCacheEnabled = fTVarSet f `vsUnionCanon` fTVarSet a
        | otherwise       = vsEmpty
    tf = tFlags f .&. tFlags a
    {-# INLINE new #-}
    new n = let raw | groundNew fvs = ITAp_ n fvs tf (groundKindOf raw) f a
                    | otherwise     = ITAp_ n fvs tf Nothing f a
            in  raw
    goFast st@(InternTable im m n) =
        case IM.lookup cf im >>= IM.lookup ca of
          Just t  -> (st, t)
          Nothing -> let !t = new n
                         im' = IM.insertWith IM.union cf (IM.singleton ca t) im
                     in  (InternTable im' m (n+1), t)
    go key st@(InternTable im m n) =
        case M.lookup key m of
          Just t  -> (st, t)
          Nothing -> let t = new n
                     in  (InternTable im (M.insert key t m) (n+1), t)

{-# NOINLINE mkITForAll #-}
mkITForAll :: Id -> IKind -> IType -> IType
mkITForAll i k t = unsafePerformIO $ do
    let key = NKForAll ti k (tKey t)
    InternTable _ m0 _ <- readIORef internTable
    case M.lookup key m0 of
      Just t' -> return t'
      Nothing -> do
          -- deep NF at construction: the binder, the kind, the key,
          -- the set and the flags are forced before the table update,
          -- and the assertion runs after it; see internAp
          t' <- ti `deepseq` k `deepseq` key `seq` fvs `seq` tf `seq`
                atomicModifyIORef' internTable (go key)
          return $! assertConstructedNF "mkITForAll" t'
  where
    ti = tidyTypeId i
    fvs | ftvCacheEnabled = vsDeleteCanon ti (fTVarSet t)
        | otherwise       = vsEmpty
    tf = tFlags t
    go key st@(InternTable im m n) =
        case M.lookup key m of
          Just t' -> (st, t')
          Nothing -> let raw | groundNew fvs = ITForAll_ n fvs tf (groundKindOf raw) ti k t
                             | otherwise     = ITForAll_ n fvs tf Nothing ti k t
                     in  (InternTable im (M.insert key raw m) (n+1), raw)

-- The smart constructor behind the ITAp pattern synonym.  It first
-- performs the single-step type-function reduction that
-- ISyntax.normITAp used to do (same rules, same semantics), then
-- interns.  Since every ITAp is now built here, reducible
-- applications like TAdd#(2,3) can no longer be constructed at all.
--
-- These cases just handle special built-in type functions like TAdd
-- and Id__; it would be nice to get rid of this if we can make those
-- work via preds, as with user-defined type functions, but that seems
-- hard because we still need to permit them in instance heads.
--
-- NB: everything inside this module must match and build with the
-- real constructors (ITAp_): the ITAp synonym's builder is this very
-- function.
mkITAp :: IType -> IType -> IType
mkITAp (ITAp_ _ _ _ _ (ITCon op _ _) (ITNum x)) (ITNum y) | isJust (res) =
    mkNumConT (fromJust res)
  where res = opNumT op [x, y]
mkITAp (ITCon op _ _) (ITNum x) | isJust (res) =
    mkNumConT (fromJust res)
  where res = opNumT op [x]
mkITAp (ITAp_ _ _ _ _ (ITCon op _ _) (ITStr x)) (ITStr y) | isJust (res) =
    ITStr (fromJust res)
  where res = opStrT op [x, y]
mkITAp (ITCon op _ _) (ITNum x) | op == idTNumToStr =
    ITStr (mkNumFString x)

mkITAp (ITCon op _ _) a | op == idId = a

mkITAp f a = internAp f a

mkNumConT :: Integer -> IType
mkNumConT i =
    if i < 0 then
        internalError ("mkNumCon: " ++ show i)
    else
        ITNum i

-- --------------------------------
-- Deep-NF construction assertion (internal-checks builds only)
--
-- rnf below trusts that every node leaving a smart constructor is
-- already in deep normal form.  A build with -DDO_INTERNAL_CHECKS
-- (make install-src DO_INTERNAL_CHECKS=1) verifies that invariant
-- physically:
-- when a node is built, the closure graphs of its components are
-- walked with ghc-heap and any suspension found (thunk, ap, selector)
-- is an internalError naming the constructor that stored it.  IType
-- children are checked to WHNF only -- they were verified when they
-- were themselves constructed, the same induction rnf relies on -- so
-- the check is proportional to the new node's own payload, paid once
-- per unique node, and never re-walks the shared DAG.  (ITNum/ITStr
-- are built raw: their single strict fields are unboxed-at-WHNF
-- values, so there is nothing to walk.)
--
-- This is a build mode rather than a run-time flag because the check
-- needs ghc-heap: the CPP guard keeps that dependency, and the walk,
-- out of production builds.

assertConstructedNF :: String -> IType -> IType
#if defined(DO_INTERNAL_CHECKS)
{-# NOINLINE assertConstructedNF #-}
assertConstructedNF site t = unsafePerformIO $ do
    -- components forced deep at construction vs. components checked
    -- to WHNF only.  IType children are trusted by induction.  The
    -- free-variable set is evaluated throughout once it is in WHNF
    -- (Set is strict in its elements and subtrees, and an Id in WHNF
    -- is as deep as rnf sees), so a walk over it would only cost its
    -- size again for every new node.
    let (deep, whnf) = case t of
          ITForAll_ _ fvs _ _ i k b -> ([asBox i, asBox k], [asBox fvs, asBox b])
          ITAp_ _ fvs _ _ f a       -> ([], [asBox fvs, asBox f, asBox a])
          ITVar_ i                  -> ([asBox i], [])
          ITCon_ _ i k s            -> ([asBox i, asBox k, asBox s], [])
          ITNum n               -> ([asBox n], [])
          ITStr s               -> ([asBox s], [])
    mapM_ walk deep
    mapM_ whnfClosure whnf
    return t
  where
    -- The report names the kind of suspension, the site and the
    -- node's own name, read from strict fields.  It does not show
    -- the node: that would force the suspension it reports, and it
    -- would print the shared DAG below an application as a tree.
    bad :: String -> IO a
    bad what = return $! internalError
                   ("IType.assertConstructedNF: " ++ what
                    ++ " stored by " ++ site ++ " in " ++ node)
    node = case t of
          ITForAll_ _ _ _ _ i _ _ -> "ITForAll " ++ getIdString i
          ITAp_ {}                -> "ITAp"
          ITVar_ i                -> "ITVar " ++ getIdString i
          ITCon_ _ i _ _          -> "ITCon " ++ getIdString i
          ITNum _                 -> "ITNum"
          ITStr _                 -> "ITStr"
    -- dereference indirections; reject suspensions
    whnfClosure :: Box -> IO (GenClosure Box)
    whnfClosure b = do
        c <- getBoxedClosureData b
        case c of
          IndClosure { indirectee = b' }       -> whnfClosure b'
          BlackholeClosure { indirectee = b' } -> do
              -- An evaluated thunk that awaits collection points at
              -- its value.  One still under evaluation points at the
              -- thread that owns it or at the queue of threads that
              -- wait for it; ghc-heap decodes those as one of the
              -- four closures below (GHC 9.4 to 9.14).  They are not
              -- data, and a walk over them need not end.
              c' <- getBoxedClosureData b'
              case c' of
                TSOClosure {}           -> bad "thunk under evaluation"
                BlockingQueueClosure {} -> bad "thunk under evaluation"
                OtherClosure {}         -> bad "thunk under evaluation"
                UnsupportedClosure {}   -> bad "thunk under evaluation"
                _                       -> whnfClosure b'
          ThunkClosure {}    -> bad "thunk"
          APClosure {}       -> bad "thunk (AP)"
          SelectorClosure {} -> bad "thunk (selector)"
          APStackClosure {}  -> bad "thunk (AP_STACK)"
          _                  -> return c
    walk :: Box -> IO ()
    walk b = do
        c <- whnfClosure b
        case c of
          -- Id in WHNF is as deep as rnf can see: pos/mfs/fs are
          -- strict fields of types that are strict all the way down,
          -- and id_props is provenance -- exempt from the invariant
          -- just as it is invisible to Id's WHNF-only rnf (tidying
          -- sets it to [], but unoptimized record updates can leave a
          -- benign thunk of that [] behind).
          ConstrClosure { modl = "Id", name = "Id" } -> return ()
          _ -> mapM_ walk (allClosures c)
#else
assertConstructedNF _ t = t
{-# INLINE assertConstructedNF #-}
#endif

-- --------------------------------
-- Show instance
--
-- Hand-written to print the historical constructor names without the
-- intern uniques, matching what the derived instance printed before
-- hash-consing (so debug dumps are unchanged).
instance Show IType where
    showsPrec d (ITForAll_ _ _ _ _ i k t) = showParen (d > 10) $
        showString "ITForAll " . showsPrec 11 i . showString " " .
        showsPrec 11 k . showString " " . showsPrec 11 t
    showsPrec d (ITAp_ _ _ _ _ f a) = showParen (d > 10) $
        showString "ITAp " . showsPrec 11 f . showString " " .
        showsPrec 11 a
    showsPrec d (ITVar i) = showParen (d > 10) $
        showString "ITVar " . showsPrec 11 i
    showsPrec d (ITCon i k s) = showParen (d > 10) $
        showString "ITCon " . showsPrec 11 i . showString " " .
        showsPrec 11 k . showString " " . showsPrec 11 s
    showsPrec d (ITNum n) = showParen (d > 10) $
        showString "ITNum " . showsPrec 11 n
    showsPrec d (ITStr s) = showParen (d > 10) $
        showString "ITStr " . showsPrec 11 s

-- --------------------------------
-- NFData Instances
-- Every constructor is brought to deep normal form when it is built
-- (see internAp/mkITForAll/mkITCon/mkITVar), so rnf stops at the node.
-- The one exception is the lazy ground-kind field of the interior
-- nodes: it is a memo computed on first demand, so rnf does not force
-- it and the assertion does not look at it.  DO_INTERNAL_CHECKS builds
-- verify the other fields at every construction; see
-- assertConstructedNF above.
instance NFData IType where
    rnf t = t `seq` ()

instance NFData IKind where
    rnf IKStar = ()
    rnf IKNum = ()
    rnf IKStr = ()
    rnf (IKFun a b) = rnf2 a b

-- --------------------------------
-- Eq Instances
instance Eq IType where
    x == y  =  cmpT x y == EQ
    x /= y  =  cmpT x y /= EQ

instance Ord IType where
    compare x y = cmpT x y

-- ITCon is compared by Id alone.  This is justified by the
-- one-tycon-per-qualified-name invariant: BSC's front end enforces one
-- type constructor per qualified name, so a qualified Id determines its
-- (kind, sort) payload -- and all ITCon Ids are qualified, because IType
-- is born post-resolution at IConv.  The handwritten payload copies this
-- relies on are verified against the compiled Prelude by the tconcheck
-- build step (src/comp/tconcheck.hs).
--
-- The ITForAll case skips the binder kinds; that is a separate,
-- alpha-structural assumption (same binder Id in the same position implies
-- the same kind), unchanged and unrelated to the tycon invariant.
--
-- Interned interior nodes short-circuit on equal uniques (same unique
-- means the same node, hence EQ).  Uniques are never used for LT/GT.
cmpT :: IType -> IType -> Ordering
cmpT (ITForAll_ u1 _ _ _ i1 _ t1) (ITForAll_ u2 _ _ _ i2 _ t2)  -- binder kind comparison skipped (see above)
        | u1 == u2  = EQ
        | otherwise =
            case compare i1 i2 of
            EQ -> cmpT t1 t2
            o  -> o
cmpT (ITForAll _  _  _ ) _                   = LT

cmpT (ITAp _ _)          (ITForAll _  _  _)  = GT
cmpT (ITAp_ u1 _ _ _ f1 a1)  (ITAp_ u2 _ _ _ f2 a2)
        | u1 == u2  = EQ
        | otherwise =
            case cmpT f1 f2 of
            EQ -> cmpT a1 a2
            o  -> o
cmpT (ITAp _  _)         _                   = LT

cmpT (ITVar _)           (ITForAll _  _  _)  = GT
cmpT (ITVar _)           (ITAp _  _)         = GT
cmpT (ITVar i1)          (ITVar i2)          = compare i1 i2
cmpT (ITVar _)           _                   = LT

cmpT (ITCon _  _ _)      (ITForAll _  _  _)  = GT
cmpT (ITCon _  _ _)      (ITAp _ _)          = GT
cmpT (ITCon _  _ _)      (ITVar _)           = GT
cmpT (ITCon i1 _ _)      (ITCon i2 _ _)      = compare i1 i2
cmpT (ITCon _  _ _)      _                   = LT

cmpT (ITNum _)           (ITForAll _  _  _)  = GT
cmpT (ITNum _)           (ITAp _ _)          = GT
cmpT (ITNum _)           (ITVar _)           = GT
cmpT (ITNum _)           (ITCon _ _ _)       = GT
cmpT (ITNum n1)          (ITNum n2)          = compare n1 n2
cmpT (ITNum _)           _                   = LT

cmpT (ITStr s1)          (ITStr s2)          = compare s1 s2
cmpT (ITStr _)           _                   = GT

-- -----------------------------------------
-- Pretty Print instances PPrint and PVPrint

instance PPrint IKind where
    pPrint _ _ IKStar = text "*"
    pPrint _ _ IKNum = text "#"
    pPrint _ _ IKStr = text "$"
    pPrint d p (IKFun l r) = pparen (p>9) $ pPrint d 9 l <+> text "->" <+> pPrint d 10 r

instance PPrint IType where
    pPrint d p (ITForAll i k t) = ppQuant "\\/" d p i k t
    pPrint d p (ITAp (ITAp arr a) r) | arr == itArrow =
        pparen (p > 8) (sep [pPrint d 9 a <+> text "->", pPrint d 8 r])
    pPrint d p (ITAp e e') = pparen (p>9) $
        sep [pPrint d 9 e, pPrint d 10 e']
    pPrint d p (ITVar i) = pPrint d 0 i
    pPrint d p (ITCon c _ _) = pPrint d 0 c
    pPrint d p (ITNum n) = text (itos n)
    pPrint d p (ITStr s) = text (show s)

instance PVPrint IType where
    -- convert to CType and use the PVPrint instance for that
    pvPrint d p ity =
        let convITyToCTy (ITForAll _ _ t) = convITyToCTy t
            convITyToCTy (ITAp t1 t2)  = cTApplys (convITyToCTy t1)
                                                  [convITyToCTy t2]
            convITyToCTy (ITVar i)     = cTVar i
            convITyToCTy (ITCon i _ _) = cTCon i
            convITyToCTy (ITNum n)     = cTNum n noPosition
            convITyToCTy (ITStr s)     = cTStr s noPosition
        in  pvPrint d p (convITyToCTy ity)

-- ---------------------------------------------------
-- Other utility functions

-- Function type (a -> b)
itArrow :: IType
itArrow = ITCon (idArrow noPosition) (IKFun IKStar (IKFun IKStar IKStar)) tiArrow

-- Pretty print ITForAll
ppQuant :: String -> PDetail -> Int -> Id -> IKind -> IType -> Doc
ppQuant s d p i t e =
    pparen (p>0) (sep [text s <> pparen True (pPrint d 0 i <>text" ::" <+> pPrint d 0 t) <+> text ".", pPrint d 0 e])

-- ---------------------------------------------------
-- Convert ISyntax kinds/types to CType

iToCT :: IType -> CType
iToCT (ITForAll _ _ _) = internalError "IConv.iToCT: ITForAll"
iToCT (ITAp t1 t2) = TAp (iToCT t1) (iToCT t2)
iToCT (ITVar i) = internalError "IConv.iToCT: ITVar"
iToCT (ITCon i k s) = TCon (TyCon i (Just (iToCK k)) s)
iToCT (ITNum n) = TCon (TyNum n noPosition)
iToCT (ITStr s) = TCon (TyStr s noPosition)

iToCK :: IKind -> Kind
iToCK (IKStar) = KStar
iToCK (IKNum) = KNum
iToCK (IKStr) = KStr
iToCK (IKFun k1 k2) = Kfun (iToCK k1) (iToCK k2)
