{-# LANGUAGE CPP #-}
{-# LANGUAGE GeneralizedNewtypeDeriving, PatternGuards, DeriveDataTypeable #-}
-- | The CType package defines the concrete representation of types and kinds.
module CType(
  -- * Types
  Type(..), CType, TyVar(..), TyCon(..), TISort(..), StructSubType(..),

  -- ** Examining Types
  getTyVarId, getTypeKind,
  isTNum, getTNum,
  isTStr, getTStr,
  isTVar, isTCon, isIfc, isInterface, isDictType, isDictFun, isUpdateable,
  leftCon, leftTyCon, allTyCons, anyOpenTyCon, allTConNames, tyConArgs,
  splitTAp, normTAp,
  isATFAp,
  isTypeBit, isTypeString,
  isTypePrimAction, isTypeAction,
  isTypeActionValue, isTypeActionValue_,
  isTypePolyBit, bitWidth,
  isTypeUnit,
  noTyVarNo, boundTyVarNo, mkTForall,
  freshForallSkolems, freshForallSkolemsSpec, freshForallSkolemsLike,
  displayForall,
  allTyVarIds, allTyVarIdsCQ, hasTForall, hasTGenCQ,
  replaceTyVars, replaceTyVarsCQ, isGeneratedTVar,
  isSynthTyVarId, isSynthTyVar, firstDefMonadPos, freshOwnTyVarIds,
  getArrows,  getRes,
  seqCType,
  -- if the above are not sufficient, use these:
  isTypeTConNoArgs, isTypeTConArgs,
  getActionValueArg,
  isTConArrow, isTConPair,

  -- ** Constructing Types
  noType, tVar, tVarKind, cTVar, cTVarKind, cTVarNum, cTCon, cTNum, cTStr,
  cTApplys, setTypePosition,

  -- * Kinds
  Kind(..), PartialKind(..),


  -- ** Examining Kinds
  isKVar, getArgKinds, getResKind,

  -- ** Constructing Kinds
  baseKVar, mkKFun, typeEqDictId,

  -- * Type Classes
  CTypeclass(..),

  -- ** Examining Type Classes
  typeclassId,

  -- * Type class constraints
  CQType(..), CPred(..),
  getCQArrows,

        ) where

#if defined(__GLASGOW_HASKELL__) && (__GLASGOW_HASKELL__ >= 804)
import Prelude hiding ((<>))
#endif

import Data.Char(isDigit, chr)
import Data.List(union, isPrefixOf, mapAccumL)
import Data.Maybe
import qualified Data.Map as M
import qualified Data.Set as S
import qualified Data.Generics as Generic

import Eval
import PPrint
import Position
import Id
import IdPrint
import PreIds(idArrow, idPrimPair, idPrimUnit, idBit, idString,
              idPrimAction, idAction, idActionValue_, idActionValue,
              idTNumToStr, idTypeEq, mkTypeEqDictId, isTypeEqDictId)
import Util(itos)
import ErrorUtil
import Pragma(IfcPragma)
import TypeOps
import PVPrint(PVPrint(..))
import FStringCompat
import PreStrings(fsM, fsC)

-- Data structures

-- | Representation of types
data Type = TVar TyVar         -- ^ type variable
          | TCon TyCon         -- ^ type constructor
          | TAp Type Type      -- ^ type-level application
          | TGen Position Int  -- ^ quantified type variable used in type schemes
          | TForall [TyVar] CQType
                               -- quantified type argument of ConcPoly in Generic reps
          | TDefMonad Position -- ^ not used after CVParserImperative
    deriving (Show, Generic.Data, Generic.Typeable)

-- | Representation of a type variable
data TyVar = TyVar { tv_name :: Id    -- ^ name of the type variable
                   , tv_num  :: Int   -- ^ number for a generated type variable
                   , tv_kind :: Kind  -- ^ kind of the type variable
                   }
    deriving (Show, Generic.Data, Generic.Typeable)


-- | Representation of a type constructor
data TyCon = -- | A constructor for a type of value kind
             TyCon { tcon_name :: Id           -- ^ name of the type constructor
                   , tcon_kind :: (Maybe Kind) -- ^ kind of the type constructor
                   , tcon_sort :: TISort       -- ^ purpose of the type constructor
                   }
             -- | A constructor for a type of numeric kind
           | TyNum { tynum_value :: Integer  -- ^ type-level numeric value
                   , tynum_pos   :: Position -- ^ position of introduction
                   }
             -- | A constructor for a type of string kind
           | TyStr { tystr_value :: FString  -- ^ type-level string value
                   , tystr_pos   :: Position -- ^ position of introduction
                   }
    deriving (Show, Generic.Data, Generic.Typeable)

data TISort
        = -- type synonym
          TItype Integer Type
        | TIdata { tidata_cons :: [Id]
                 , tidata_enum :: Bool
                 }
        | TIstruct StructSubType [Id]
          -- primitive abstract type
          -- e.g. Integer, Bit, Module, etc.
        | TIabstract
          -- Associated type function: resolved by looking up the corresponding
          -- typeclass instance.  Stores the class that defines this type function,
          -- and the indices of the ATF params and the target param within the class's
          -- parameter list.
        | TIatf { atf_class_id   :: Id     -- the class this type function belongs to
                , atf_param_idxs :: [Int]  -- index of each ATF param in the class param list
                , atf_target_idx :: Int    -- index of the result param in the class param list
                }
        deriving (Eq, Ord, Show, Generic.Data, Generic.Typeable)


data StructSubType
        = SStruct
        | SClass
        | SDataCon { sdatacon_id :: Id
                   , sdatacon_named_fields :: Bool
                   , sdatacon_refining :: Maybe Int
                     -- Nothing = ordinary constructor;
                     --   Just k  = refining/existential constructor with k leading _ev fields
                   }
        | SInterface [IfcPragma]
        deriving (Eq, Ord, Show, Generic.Data, Generic.Typeable)

type CType = Type

-- | Representation of kinds
data Kind = KStar           -- ^ kind of a simple value type
          | KNum            -- ^ kind of a simple numeric type
          | KStr            -- ^ kind of a simple string type
          | Kfun Kind Kind  -- ^ kind of type constructors (type-level function)
          | KVar Int        -- ^ generated kind variable (used only during kind inference)
    deriving (Eq, Ord, Show, Generic.Data, Generic.Typeable)

-- Used for providing partial Kind information
data PartialKind
        = PKNoInfo -- this is what makes it partial
        | PKStar
        | PKNum
        | PKStr
        | PKfun PartialKind PartialKind
        deriving (Eq, Ord, Show)

-- | A named typeclass
newtype CTypeclass = CTypeclass Id
    deriving (Eq, Ord, Show, PPrint, HasPosition, NFData, Generic.Data)

-- | Representation of the provisos and other class constraints
data CPred = CPred { cpred_tc   :: CTypeclass  -- ^ constraint class, e.g., "Eq"
                   , cpred_args :: [CType]     -- ^ argument types
                   }
        deriving (Eq, Ord, Show, Generic.Data)

-- Eq instances

-- | used to do the sorting of instances
-- so that overlapping matches go to the most specific
-- TAp first because it brings forward instances with larger structure
-- see the Has_tpl_n instances in the Prelude
cmp :: Type -> Type -> Ordering
cmp (TAp f1 a1) (TAp f2 a2) = compare (f1, a1) (f2, a2)
cmp (TAp _  _)  _           = LT
cmp (TCon c1) (TCon c2) = compare c1 c2
cmp (TCon _)  (TAp _ _) = GT
cmp (TCon _)  _         = LT
cmp (TVar _) (TCon _)   = GT
cmp (TVar _) (TAp _ _)  = GT
cmp (TVar v1) (TVar v2) = compare v1 v2
cmp (TVar _)  _         = LT
cmp (TGen _ i1) (TGen _ i2) = compare i1 i2
cmp (TGen _ _) (TForall _ _) = LT
cmp (TGen _ _) (TDefMonad _) = LT
cmp (TGen _ _) _        = GT
cmp (TForall vs1 q1) (TForall vs2 q2) =
    compare (map tv_kind vs1, vs1, q1) (map tv_kind vs2, vs2, q2)
cmp (TForall _ _) (TDefMonad _) = LT
cmp (TForall _ _) _     = GT
cmp (TDefMonad _) (TDefMonad _) = EQ
cmp (TDefMonad _) _  = GT

instance Eq Type where
    x == y  =  cmp x y == EQ

instance Eq TyVar where
    TyVar i n _ == TyVar i' n' _  =  (n, i) == (n', i')

instance Eq TyCon where
    TyCon i k _ == TyCon i' k' _  =  qualEq i i' && k == k'
    TyNum i _   == TyNum i' _     =  i == i'
    TyStr s _   == TyStr s' _     =  s == s'
    _           == _              =  False

-- Ord instances

instance Ord Type where
    compare x y = cmp x y

instance Ord TyVar where
    TyVar i n _ <= TyVar i' n' _  =  (n, i) <= (n', i')
    TyVar i n _ <  TyVar i' n' _  =  (n, i) <  (n', i')
    TyVar i n _ >= TyVar i' n' _  =  (n, i) >= (n', i')
    TyVar i n _ >  TyVar i' n' _  =  (n, i) >  (n', i')
    TyVar i n _ `compare` TyVar i' n' _  =  (n, i) `compare` (n', i')

instance Ord TyCon where
    TyCon i k _ `compare` TyCon i' k' _   =  (getIdBase i, getIdQual i, k) `compare` (getIdBase i', getIdQual i', k')
    TyCon _ _ _ `compare` TyNum _  _      =  LT
    TyCon _ _ _ `compare` TyStr _  _      =  LT
    TyNum _ _   `compare` TyCon _  _  _   =  GT
    TyNum i _   `compare` TyNum i' _      =  i `compare` i'
    TyNum _ _   `compare` TyStr _  _      =  LT
    TyStr _ _   `compare` TyCon _  _  _   =  GT
    TyStr _ _   `compare` TyNum _  _      =  GT
    TyStr s _   `compare` TyStr s' _      =  s `compare` s'





instance PPrint Type where
    pPrint d p (TCon (TyCon unit _ _)) | unit == idPrimUnit = text "()"
    pPrint d p (TCon c) = pPrint d 0 c
    pPrint d p (TVar i) = pPrint d 0 i
    pPrint d p (TAp (TAp (TCon pair) a) b) | isTConPair pair =
        pparen (p >= 0) (sep [pPrint d 0 a <> text ",", pPrint d (-1) b])
    pPrint d p (TAp (TAp (TCon arr) a) r) | isTConArrow arr =
        pparen (p > 8) (sep [pPrint d 9 a <+> text "->", pPrint d 8 r])
    pPrint d p (TAp e e') = pparen (p>9) $
        sep [pPrint d 9 e, pPrint d 10 e']
    pPrint d p (TDefMonad _) = text ("TDefMonad")
    pPrint d p (TGen _ n) = pparen True (text "TGen" <+> pPrint d p n)
    pPrint d p (TForall [] cqt@(CQType [] _)) = pPrint d p cqt
    pPrint d p (TForall [] cqt) = pparen (p > 0) (pPrint d 0 cqt)
    pPrint d p (TForall vs cqt) =
        let (dvs, dcqt) = displayForall vs cqt
        in  pparen (p > 0) $
            sep [text "forall" <+>
                 sep [pparen True (pPrint d 0 v <+> text "::" <+> pPrint d 0 (tv_kind v)) | v <- dvs] <+>
                 text ".",
                 pPrint d 0 dcqt]

instance NFData Type where
    rnf (TVar v) = rnf v
    rnf (TCon c) = rnf c
    rnf (TAp t1 t2) = rnf2 t1 t2
    rnf (TGen p i) = rnf2 p i
    rnf (TForall vs cqt) = rnf2 vs cqt
    rnf (TDefMonad _) = ()

instance HasPosition Type where
    getPosition (TVar var) = getPosition var
    getPosition (TCon con) = getPosition con
    getPosition (TAp f a) = getPosition f `bestPosition` getPosition a
    getPosition (TGen pos _) = pos
    getPosition (TForall _ cqt) = getPosition cqt
    getPosition (TDefMonad pos) = pos

instance NFData TyVar where
    rnf (TyVar i n k) = rnf3 i n k

instance HasPosition TyVar where
    getPosition (TyVar name _ _) = getPosition name

getTyVarId :: TyVar -> Id
getTyVarId = tv_name

instance PPrint TyVar where
    pPrint d _ (TyVar i _ _)
        | isBadId i && "_wild#" `isPrefixOf` getIdBaseString i = text "_"
        | otherwise = ppVarId d i

instance PPrint TyCon where
    pPrint d _ (TyCon i _ _)
        | d /= PDDebug && isTypeEqDictId i =
            ppConId d (setIdPosition (getPosition i) idTypeEq)
        | otherwise = ppConId d i
    pPrint d _ (TyNum i _) = text (itos i)
    pPrint d _ (TyStr s _) = text (show s)

instance NFData TyCon where
    rnf (TyCon i k s) = rnf3 i k s
    rnf (TyNum i p) = rnf2 i p
    rnf (TyStr s p) = rnf2 s p

instance HasPosition TyCon where
    getPosition (TyCon name k _) = getPosition name
    getPosition (TyNum _ pos) = pos
    getPosition (TyStr _ pos) = pos

instance HasPosition CQType where
    -- prefer t to ps, since that is a better position for BSV
    getPosition (CQType ps t) = getPosition t `bestPosition` getPosition ps

instance HasPosition CPred where
    getPosition (CPred c ts) = getPosition (c, ts)

data CQType = CQType [CPred] CType
    deriving (Eq, Ord, Show, Generic.Data)

instance NFData CQType where
    rnf (CQType ps t) = rnf2 ps t


{-
-- should typeclass ids be equal if they are qualEq?
instance Eq CTypeclass where
  (==) (CTypeclass i) (Ctypeclass i') = qualEq i i'

instance Ord CTypeclass where
  compare (CTypeclass i) (CTypeclass i') | qualEq i i' = EQ
                                         | otherwise  = compare i i'
-}

-- This function is dangerous, it allows a CTypeclass to be "coerced" in type to a
-- bare Id, which in turn might be interpreted as something else.
typeclassId :: CTypeclass -> Id
typeclassId (CTypeclass i) = i

instance PVPrint CTypeclass where
   pvPrint d p (CTypeclass i) = pvPrint d p i

instance NFData CPred where
    rnf (CPred c ts) = rnf2 c ts

instance PPrint CQType where
    pPrint d p (CQType [] ct) = pPrint d p ct
    pPrint d p (CQType preds ct) = sep [text "(" <> sepList (map (pPrint d 0) preds) (text ",") <> text ")" <+> text "=>", pPrint d 0 ct]

instance PPrint CPred where
    pPrint d p (CPred (CTypeclass c) []) = ppConId d c
    pPrint d p (CPred (CTypeclass c) ts) = ppConId d c <+> sep (map (pPrint d (maxPrec+1)) ts)

noTyVarNo :: Int
noTyVarNo = -1

boundTyVarNo :: Int
boundTyVarNo = -2

forallBindersAtLevel :: Int -> [(Bool, Kind)] -> [TyVar]
forallBindersAtLevel lvl specs =
    zipWith (\j (isSyn, k) ->
               let pfx   = if isSyn then "_ts#" else "_t#"
                   rawId = mkId noPosition (mkFString (pfx ++ itos lvl ++ "_" ++ itos j))
                   bvId  = if isSyn then setBadId rawId else rawId
               in  TyVar bvId boundTyVarNo k)
            [(0 :: Int)..] specs

-- a quantifier variable that still has the name mkTForall gave it
-- (a visible one is not a bad identifier, so the name decides)
isCanonForallBinder :: TyVar -> Bool
isCanonForallBinder (TyVar i _ _) =
    let s = getIdBaseString i
    in  isBadId i || "_t#" `isPrefixOf` s || "_ts#" `isPrefixOf` s

nestedForallDepth :: Type -> Int
nestedForallDepth (TForall _ cqt) = 1 + nestedForallDepthCQ cqt
nestedForallDepth (TAp l r)       = max (nestedForallDepth l) (nestedForallDepth r)
nestedForallDepth _               = 0

nestedForallDepthCQ :: CQType -> Int
nestedForallDepthCQ (CQType ps body) =
    foldr max (nestedForallDepth body) [nestedForallDepth arg | CPred _ ts <- ps, arg <- ts]

-- Canonical constructor for AST TForall nodes: assigns internal `#`-namespaced
-- binders indexed by bottom-up quantifier nesting level so bound names can
-- never collide with user identifiers, generated metavariables, or inner
-- quantifiers, preserving whether each binder is user-visible (`_t#...`) or
-- compiler-synthesized (`_ts#...` marked `setBadId`), and ensuring
-- alpha-equivalent forms with matching visibility share identical Eq/Ord.
mkTForall :: [TyVar] -> CQType -> Type
-- with no variable and no proviso there is nothing to quantify
mkTForall [] (CQType [] body) = body
mkTForall vs cqt =
    let vsSet   = S.fromList [i | TyVar i _ _ <- vs]
        freeIds = allTyVarIdsCQ cqt S.\\ vsSet
        lvl0    = nestedForallDepthCQ cqt
        specs   = [ (isSynthTyVar v, tv_kind v) | v <- vs ]
        pickLvl lvl =
            let cand = forallBindersAtLevel lvl specs
            in  if any (\(TyVar bi _ _) -> S.member bi freeIds) cand
                then pickLvl (lvl + 1)
                else cand
        bvs = pickLvl lvl0
    in  TForall bvs (replaceTyVarsCQ (zip vs (map TVar bvs)) cqt)

allTyVarIds :: Type -> S.Set Id
allTyVarIds (TVar (TyVar i _ _)) = S.singleton i
allTyVarIds (TAp l r)            = allTyVarIds l `S.union` allTyVarIds r
allTyVarIds (TForall vs cqt)     =
    S.fromList [i | TyVar i _ _ <- vs] `S.union` allTyVarIdsCQ cqt
allTyVarIds _                    = S.empty

allTyVarIdsCQ :: CQType -> S.Set Id
allTyVarIdsCQ (CQType ps body) =
    S.unions (allTyVarIds body : [allTyVarIds arg | CPred _ ts <- ps, arg <- ts])

freshForallSkolemsSpec :: S.Set Id -> [(Bool, Kind)] -> [TyVar]
freshForallSkolemsSpec avoidIds = go avoidIds (0 :: Int)
  where
    go _ _ [] = []
    go used j ((isSyn, k) : rest) =
        let pfx   = if isSyn then "_fsks#" else "_fsk#"
            rawId = mkId noPosition (mkFString (pfx ++ itos j))
            i     = if isSyn then setBadId rawId else rawId
        in  if S.member i used
            then go used (j + 1) ((isSyn, k) : rest)
            else TyVar i boundTyVarNo k : go (S.insert i used) (j + 1) rest

freshForallSkolemsLike :: S.Set Id -> [TyVar] -> [TyVar]
freshForallSkolemsLike avoidIds vs =
    freshForallSkolemsSpec avoidIds [ (isSynthTyVar v, tv_kind v) | v <- vs ]

freshForallSkolems :: S.Set Id -> [Kind] -> [TyVar]
freshForallSkolems avoidIds ks =
    freshForallSkolemsSpec avoidIds [ (True, k) | k <- ks ]

-- Render internal `_t#<lvl>_<idx>` binders as friendly `t0`, `t1`, ... names
-- disjoint from all free identifiers in the body.  The quantifiers inside
-- the body are named in the same step, so that none of them reuses a name
-- of a quantifier around it.
displayForall :: [TyVar] -> CQType -> ([TyVar], CQType)
displayForall vs0 cqt0
    -- named already, as part of a quantifier around this one
    | not (any isCanonForallBinder vs0) = (vs0, cqt0)
    | otherwise = display (allTyVarIdsCQ cqt0 S.\\ S.fromList (map getTyVarId vs0)) vs0 cqt0
  where
    display used vs cqt =
        let dvs = pickDisp used (0 :: Int) (map tv_kind vs)
            used' = foldr (S.insert . getTyVarId) used dvs
            CQType ps body = replaceTyVarsCQ (zip vs (map TVar dvs)) cqt
        in  (dvs, CQType [CPred c (map (inner used') ts) | CPred c ts <- ps]
                         (inner used' body))
    inner used (TAp l r) = TAp (inner used l) (inner used r)
    inner used (TForall vs cqt) = uncurry TForall (display used vs cqt)
    inner _ t = t
    pickDisp _ _ [] = []
    pickDisp used j (k:ks) =
        let i = mkId noPosition (mkFString ("t" ++ itos j))
        in  if S.member i used
            then pickDisp used (j + 1) (k:ks)
            else TyVar i boundTyVarNo k : pickDisp (S.insert i used) (j + 1) ks

hasTForall :: Type -> Bool
hasTForall (TForall {}) = True
hasTForall (TAp l r)    = hasTForall l || hasTForall r
hasTForall _            = False

hasTGen :: Type -> Bool
hasTGen (TGen {})         = True
hasTGen (TAp l r)         = hasTGen l || hasTGen r
hasTGen (TForall _ cqt)   = hasTGenCQ cqt
hasTGen _                 = False

hasTGenCQ :: CQType -> Bool
hasTGenCQ (CQType ps body) =
    hasTGen body || any hasTGen [arg | CPred _ ts <- ps, arg <- ts]

replaceTyVars :: [(TyVar, Type)] -> Type -> Type
replaceTyVars [] t = t
replaceTyVars pairs t0 = go (M.fromList pairs) t0
  where
    go m v@(TVar u) = M.findWithDefault v u m
    go m (TAp l r)  = normTAp (go m l) (go m r)
    go m tf@(TForall vs cqt) =
        let m' = foldr M.delete m vs
        in  if M.null m'
            then tf
            else
              let rhsIds = S.unions (map allTyVarIds (M.elems m'))
                  vsIds  = S.fromList [i | TyVar i _ _ <- vs]
                  (vsOpen, CQType psOpen bodyOpen)
                      | S.null (S.intersection vsIds rhsIds) && not (any hasTForall (M.elems m')) =
                          (vs, cqt)
                      | otherwise =
                          let avoid = S.unions [allTyVarIds tf, rhsIds,
                                                S.fromList (map getTyVarId (M.keys m'))]
                              sks = freshForallSkolemsLike avoid vs
                          in  (sks, replaceTyVarsCQ (zip vs (map TVar sks)) cqt)
                  cqt' = CQType [CPred c (map (go m') ts) | CPred c ts <- psOpen]
                                (go m' bodyOpen)
              in  if vsOpen == vs && not (any hasTForall (M.elems m'))
                  then TForall vs cqt'
                  else mkTForall vsOpen cqt'
    go _ t = t

replaceTyVarsCQ :: [(TyVar, Type)] -> CQType -> CQType
replaceTyVarsCQ [] cqt = cqt
replaceTyVarsCQ pairs (CQType ps body) =
    CQType [CPred c (map (replaceTyVars pairs) ts) | CPred c ts <- ps]
           (replaceTyVars pairs body)

tVarKind :: Id -> Kind -> TyVar
tVarKind i k = TyVar i noTyVarNo k

tVar :: Id -> TyVar
-- XXX KVar (-42) below is a hack so that undefined is not visible
-- XXX when deriving Show
tVar i = tVarKind i (KVar (-42))

cTVar :: Id -> CType
cTVar i = TVar (tVar i)

cTVarKind :: Id -> Kind -> CType
cTVarKind name kind = TVar (tVarKind name kind)

cTVarNum :: Id -> CType
cTVarNum name = cTVarKind name KNum

cTCon :: Id -> CType
cTCon i | all isDigit s = cTNum (read s) (getIdPosition i)
        | head s == '"' = cTStr (mkFString $ read s) (getIdPosition i)
  where s = getIdString i
cTCon i = TCon (TyCon i Nothing TIabstract)

cTNum :: Integer -> Position -> CType
cTNum n pos = TCon (TyNum n pos)

isTNum :: CType -> Bool
isTNum (TCon (TyNum _ _)) = True
isTNum _ = False

getTNum :: CType -> Integer
getTNum (TCon (TyNum n _)) = n
getTNum t = internalError $ "getTNum: not a type-level integer -- " ++ (show t)

cTStr :: FString -> Position -> CType
cTStr s pos = TCon (TyStr s pos)

isTStr :: CType -> Bool
isTStr (TCon (TyStr _ _)) = True
isTStr _ = False

getTStr :: CType -> FString
getTStr (TCon (TyStr s _)) = s
getTStr t = internalError $ "getTNum: not a type-level string -- " ++ (show t)

isTVar :: Type -> Bool
isTVar (TVar _) = True
isTVar _ = False

isTCon :: Type -> Bool
isTCon (TCon _) = True
isTCon _ = False

isGeneratedTVar :: TyVar -> Bool
isGeneratedTVar (TyVar _ n _) = n >= 0

isIfc :: StructSubType -> Bool
isIfc SInterface {} = True
--isIfc SStruct = True -- XXX why??
isIfc _ = False

isInterface :: CType -> Bool
isInterface t | Just (TyCon _ _ (TIstruct s _)) <- leftTyCon t = isIfc s
isInterface _ = False

isDictType :: CType -> Bool
isDictType t | Just (TyCon _ _ (TIstruct SClass _)) <- leftTyCon t = True
isDictType _ = False

isDictFun :: CType -> Bool
isDictFun t = all isDictType (res:args)
  where (args, res) = getArrows t

isUpdateable :: StructSubType -> Bool
isUpdateable SStruct = True
isUpdateable SInterface {} = True
isUpdateable _ = False

noType :: Type
noType = TGen noPosition (-1)

getCQArrows :: CQType -> ([CQType], CQType)
getCQArrows (CQType preds ctype) =
    let (args, result) = getArrows ctype
    in  (map (CQType preds) args, CQType preds result)

getArrows :: Type -> ([Type], Type)
getArrows t = getArrowsAccum [] t
    where getArrowsAccum ts (TAp (TAp (TCon arr) a) r) | isTConArrow arr
                              = getArrowsAccum (a:ts) r
          getArrowsAccum ts r = (reverse ts, r)

getRes :: Type -> Type
getRes t = snd (getArrows t)

-- Total: this is also asked of types that have not been kind-checked,
-- where the head of an application can be a numeric or string literal.
isTConArrow :: TyCon -> Bool
isTConArrow (TyCon i _ _) =  i == idArrow noPosition
isTConArrow _ = False

isTConPair :: TyCon -> Bool
isTConPair (TyCon i _ _) =  i == idPrimPair
isTConPair t = internalError("isTConPair: not TCon " ++ show t)

-- is a type a specific TCon with no arguments
isTypeTConNoArgs :: Id -> Type -> Bool
isTypeTConNoArgs cid (TCon (TyCon i _ _)) | (i == cid) = True
isTypeTConNoArgs _ _ = False

-- is a type a specific TCon with arguments
isTypeTConArgs :: Id -> Type -> Bool
isTypeTConArgs cid (TAp (TCon (TyCon i _ _)) _) | (i == cid) = True
isTypeTConArgs _ _ = False

isTypeBit, isTypeString, isTypePrimAction, isTypeAction :: Type -> Bool
isTypeBit          = isTypeTConArgs   idBit
isTypeString       = isTypeTConNoArgs idString
isTypePrimAction   = isTypeTConNoArgs idPrimAction
isTypeAction       = isTypeTConNoArgs idAction

isTypeActionValue, isTypeActionValue_, isTypeUnit :: Type -> Bool
isTypeActionValue  = isTypeTConArgs   idActionValue
isTypeActionValue_ = isTypeTConArgs   idActionValue_
isTypeUnit         = isTypeTConNoArgs  idPrimUnit

getActionValueArg :: Type -> Type
getActionValueArg (TAp (TCon (TyCon i _ _)) arg) | (i == idActionValue) = arg
getActionValueArg t = internalError ("getActionValueArg: " ++ ppReadable t)

-- These are used during foreign function processing to determine if arguments
-- and return values are polymorphic or of a known size.
isTypePolyBit :: Type -> Bool
isTypePolyBit (TAp (TCon (TyCon i _ _)) (TAp (TCon (TyCon i' _ _)) arg))
  | (i == idActionValue) || (i == idActionValue_), (i' == idBit) = isTVar arg
isTypePolyBit (TAp (TCon (TyCon i _ _)) arg)
  | (i == idBit) || (i == idActionValue) || (i == idActionValue_) = isTVar arg
isTypePolyBit _ = False

-- Note that this is only used for foreign functions, so it does not currently handle tuples of Bits
bitWidth :: Type -> Integer
bitWidth (TAp (TCon (TyCon i _ _)) (TAp (TCon (TyCon i' _ _)) arg))
  | ((i == idActionValue) || (i == idActionValue_)) &&
    (i' == idBit) &&
    (isTNum arg) = getTNum arg
bitWidth (TAp (TCon (TyCon i _ _)) arg)
  | (i == idBit) && (isTNum arg) = getTNum arg
bitWidth t =
  internalError $ "bitWidth: not a Bit type of known width -- " ++ (show t)


cTApplys :: CType -> [CType] -> CType
cTApplys t ts = foldl TAp t ts

leftCon :: CType -> Maybe Id
leftCon (TAp f _) = leftCon f
leftCon (TCon (TyCon i _ _)) = Just i
leftCon _ = Nothing

leftTyCon :: CType -> Maybe TyCon
leftTyCon (TAp f _) = leftTyCon f
leftTyCon (TCon tc) = Just tc
leftTyCon _ = Nothing

tyConArgs :: CType -> [CType]
tyConArgs (TAp f a) = tyConArgs f ++ [a]
tyConArgs (TCon _) = []
tyConArgs t = internalError("tyConArgs: " ++ show t)

allTyCons :: CType -> [TyCon]
allTyCons (TCon c) = [c]
allTyCons (TAp f a) = allTyCons f `union` allTyCons a
allTyCons (TForall _ (CQType ps body)) =
    foldr union (allTyCons body) [allTyCons arg | CPred _ ts <- ps, arg <- ts]
allTyCons _ = []

-- Short-circuiting check for type constructors outside opaque TForall bodies
-- (used where expTFun/expandSyn do not descend under TForall).
anyOpenTyCon :: (TyCon -> Bool) -> CType -> Bool
anyOpenTyCon p (TCon c)  = p c
anyOpenTyCon p (TAp f a) = anyOpenTyCon p f || anyOpenTyCon p a
anyOpenTyCon _ _         = False

getTConName :: TyCon -> Maybe Id
getTConName (TyCon i _ _) = Just i
getTConName (TyNum {}) = Nothing
getTConName (TyStr {}) = Nothing

allTConNames :: CType -> [Id]
allTConNames = mapMaybe getTConName . allTyCons

-- like the above functions, but works even if the left-most is not a tycon
splitTAp :: CType -> (CType, [CType])
splitTAp (TAp f a) = let (l,as) = splitTAp f
                     in  (l,as ++ [a])
splitTAp t = (t,[])

-- Copied from normITAp
normTAp :: Type -> Type -> Type
normTAp (TAp (TCon (TyCon op _ _)) (TCon (TyNum x xpos))) (TCon (TyNum y ypos))
        | isJust (res) = cTNum (fromJust res) (getPosition op)
  where res = opNumT op [x, y]

normTAp (TCon (TyCon op _ _)) (TCon (TyNum x xpos))
        | isJust (res) = cTNum (fromJust res) (getPosition op)
  where res = opNumT op [x]

normTAp (TAp (TCon (TyCon op _ _)) (TCon (TyStr x xpos))) (TCon (TyStr y ypos))
        | isJust (res) = cTStr (fromJust res) (getPosition op)
  where res = opStrT op [x, y]

normTAp (TCon (TyCon op _ _)) (TCon (TyNum x xpos))
        | op == idTNumToStr = cTStr (mkNumFString x) (getPosition op)

normTAp f a = TAp f a

isATFAp :: Type -> Bool
isATFAp t0 =
    let (f, as) = splitTAp t0
    in case f of
        TCon (TyCon _ _ (TIatf { atf_param_idxs = pIdxs })) -> length as == length pIdxs
        _ -> False

getTypeKind :: Type -> Maybe Kind
getTypeKind (TVar (TyVar _ _ k))  = Just k
getTypeKind (TCon (TyCon _ mk _)) = mk
getTypeKind (TCon (TyNum _ _)) = Just KNum
getTypeKind (TCon (TyStr _ _)) = Just KStr
getTypeKind (TAp t1 t2) = case (getTypeKind t1) of
                            Just (Kfun k1 k2) -> Just k2
                            _ -> Nothing -- don't know or isn't Kfun
getTypeKind (TForall _ _) = Just KStar
getTypeKind _ = Nothing

----

-- KIMisc.newKVar starts at this number
baseKVar :: Int
baseKVar = 1000

isKVar :: Kind -> Bool
isKVar (KVar _) = True
isKVar _ = False

-- Display the kind variable with letters
showKVar :: Int -> String
showKVar v =
    let
        makeDigit x = chr (x + 97)  -- 97 = ASCII a

        showDigits :: Int -> String
        showDigits x | (x < 26) = [makeDigit x]
        showDigits x = (showDigits (x `div` 26)) ++ [makeDigit (x `mod` 26)]
    in
        if (v < baseKVar)
        then (itos v)
        else (showDigits (v - baseKVar))

-- this differs from the version in KIMisc because it does not include the kind of the result
getArgKinds :: Kind -> [Kind]
getArgKinds (Kfun a b) = a : getArgKinds b
getArgKinds _ = []

getResKind :: Kind -> Kind
getResKind (Kfun a b) = getResKind b
getResKind k = k

mkKFun :: [Kind] -> Kind -> Kind
mkKFun []     k = k
mkKFun (a:as) k = Kfun a (mkKFun as k)

-- Deterministic dictionary TyCon Id for TypeEq at kind k, preserving a
-- one-(Kind, TISort)-per-Id invariant across non-* kinds.
typeEqDictId :: Kind -> Id
typeEqDictId KStar = idTypeEq
typeEqDictId k     = mkTypeEqDictId (encKind k)
  where
    encKind KStar      = "*"
    encKind KNum       = "#"
    encKind KStr       = "$"
    encKind (Kfun a b) = "(" ++ encKind a ++ "->" ++ encKind b ++ ")"
    encKind (KVar n)   = "k" ++ itos n

instance PPrint Kind where
    pPrint _ _ KStar = text "*"
    pPrint _ _ KNum = text "#"
    pPrint _ _ KStr = text "$"
    pPrint d p (Kfun l r) = pparen (p>9) $ pPrint d 10 l <+> text "->" <+> pPrint d 9 r
    pPrint _ _ (KVar i) = text (showKVar i)

instance NFData Kind where
    rnf KStar = ()
    rnf KNum = ()
    rnf KStr = ()
    rnf (Kfun k1 k2) = rnf2 k1 k2
    rnf (KVar n) = rnf n

----

instance PPrint PartialKind where
    pPrint _ _ PKNoInfo = text "?"
    pPrint _ _ PKStar = text "*"
    pPrint _ _ PKNum = text "#"
    pPrint _ _ PKStr = text "$"
    pPrint d p (PKfun l r) =
        pparen (p>9) $ pPrint d 10 l <+> text "->" <+> pPrint d 9 r

instance NFData PartialKind where
    rnf PKNoInfo = ()
    rnf PKStar = ()
    rnf PKNum = ()
    rnf PKStr = ()
    rnf (PKfun k1 k2) = rnf2 k1 k2

----

instance PPrint TISort where
    pPrint d p (TItype n t) = pparen (p>0) $ text "TItype" <+> pPrint d 0 n <+> pPrint d 1 t
    pPrint d p (TIdata is enum) = pparen (p>0) $ text (if enum then "TIdata (enum)" else "TIdata") <+> pPrint d 1 is
    pPrint d p (TIstruct ss is) = pparen (p>0) $ text "TIstruct" <+> pPrint d 1 ss <+> pPrint d 1 is
    pPrint d p (TIabstract) = text "TIabstract"
    pPrint d p (TIatf { atf_param_idxs = pIdxs, atf_class_id = cls }) =
        pparen (p>0) $ text "TIatf" <+> pPrint d 0 (length pIdxs) <+> pPrint d 0 cls

instance NFData TISort where
    rnf (TItype i t) = rnf2 i t
    rnf (TIdata is enum) = rnf2 is enum
    rnf (TIstruct ss is) = rnf2 ss is
    rnf (TIabstract) = ()
    rnf (TIatf { atf_class_id = c, atf_param_idxs = ps, atf_target_idx = t }) =
        rnf3 c ps t

instance PPrint StructSubType where
    pPrint _ _ ss = text (show ss)

instance NFData StructSubType where
    rnf SStruct = ()
    rnf SClass = ()
    rnf (SDataCon i nm mrev) = rnf3 i nm mrev
    rnf (SInterface ps) = rnf ps

-- Force evaluation of a Ctype
seqCType :: CType -> CType
seqCType t@(TVar v) = seq v t
seqCType t@(TCon c) = t
seqCType t@(TAp t1 t2) = seq (seqCType t1) (seq (seqCType t2) t)
seqCType t@(TGen _ _) = t
seqCType t@(TForall vs cqt) = seq (rnf2 vs cqt) t
seqCType t@(TDefMonad _) = t

----
setTypePosition :: Position -> Type -> Type
setTypePosition pos (TVar (TyVar id n k)) = (TVar (TyVar (setIdPosition pos id) n k))
setTypePosition pos (TCon (TyCon id k s)) = (TCon (TyCon (setIdPosition pos id) k s))
setTypePosition pos (TCon (TyNum n _)) = (TCon (TyNum n pos))
setTypePosition pos (TCon (TyStr s _)) = (TCon (TyStr s pos))
setTypePosition pos (TAp f a) = (TAp (setTypePosition pos f) (setTypePosition pos a))
setTypePosition pos (TGen _ n)    = (TGen pos n)
setTypePosition pos (TForall vs (CQType ps body)) =
    TForall vs (CQType [CPred c (map (setTypePosition pos) ts) | CPred c ts <- ps]
                       (setTypePosition pos body))
setTypePosition pos (TDefMonad _) = (TDefMonad pos)

-- Names for the type variables of a field's own in the signature that its
-- default clause is checked against: the declared name where it is free (it
-- is the name that messages show), otherwise a name derived from it that
-- cannot be written.
freshOwnTyVarIds :: S.Set Id -> [Id] -> [Id]
freshOwnTyVarIds avoid0 = snd . mapAccumL pick avoid0
  where
    pick used d =
        let derived n = mkId (getIdPosition d)
                             (mkFString (getIdBaseString d ++ "#" ++
                                         (if n == 0 then "" else itos n)))
            cands = d : map derived [(0 :: Int) ..]
        in  case filter (\ c -> not (S.member c used)) cands of
              (c : _) -> (S.insert c used, c)
              [] -> internalError "CType.freshOwnTyVarIds"

-- True for compiler-synthesized type-variable identifiers on declared
-- signatures: CtxRed _v* variables, Classic anonymous _ proviso wildcards
-- (_wild#*), and BSV implicit module monad/context variables (_m__, _c__).
isSynthTyVarId :: Id -> Bool
isSynthTyVarId i =
    isBadId i || (isInternal i && let fs = getIdBase i in fs == fsM || fs == fsC)

isSynthTyVar :: TyVar -> Bool
isSynthTyVar (TyVar i _ _) = isSynthTyVarId i

firstDefMonadPos :: Type -> Maybe Position
firstDefMonadPos (TDefMonad pos) = Just pos
firstDefMonadPos (TAp f a) =
    case firstDefMonadPos f of
      Just pos -> Just pos
      Nothing  -> firstDefMonadPos a
firstDefMonadPos (TForall _ (CQType ps body)) =
    foldr (\t acc -> case firstDefMonadPos t of { Just pos -> Just pos; Nothing -> acc })
          (firstDefMonadPos body)
          [ arg | CPred _ ts <- ps, arg <- ts ]
firstDefMonadPos _ = Nothing
