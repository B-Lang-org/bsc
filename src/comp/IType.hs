{-# LANGUAGE CPP #-}
{-# LANGUAGE DeriveDataTypeable #-}

module IType(
  IType(..)
  ,IKind(..)
  ,TKey(..)
  ,unTKey
  ,itArrow
  ,iToCT
  ,iToCK
   )
    where

#if defined(__GLASGOW_HASKELL__) && (__GLASGOW_HASKELL__ >= 804)
import Prelude hiding ((<>))
#endif

import qualified Data.Map as M
import ErrorUtil(internalError)
import Id(Id, mkId, isBadId, setBadId, setIdPosition)
import PreIds(idArrow, idConcPoly, idTypeEq, isTypeEqDictId)
import CType(Type(..), CType, TyVar(..), TyCon(..), Kind(..),
             TISort(..), StructSubType(..), CQType(..), CPred(..), CTypeclass(..),
             boundTyVarNo, mkTForall, splitTAp,
             cTApplys, cTVar, cTCon, cTNum, cTStr)
import StdPrel(tiArrow)
import Eval(NFData(..), rnf3, rnf2, rnf)
import PPrint
import PFPrint
import Position(noPosition, getPosition)
import Util(itos)
import FStringCompat(FString, mkFString)
import qualified Data.Generics as Generic

-- ==============================
-- IKind, IType

data IKind
        = IKStar
        | IKNum
        | IKStr
        | IKFun IKind IKind
        deriving (Eq, Ord, Show, Generic.Data, Generic.Typeable)

data IType
        = ITForAll Id IKind IType
        | ITAp IType IType
        | ITVar Id
        | ITCon Id IKind TISort
        | ITNum Integer
        | ITStr FString
        deriving (Show, Generic.Data, Generic.Typeable)

-- --------------------------------
-- NFData Instances
instance NFData IType where
    rnf (ITForAll i k t) = rnf3 i k t
    rnf (ITAp a b) = rnf2 a b
    rnf (ITVar i) = rnf i
    rnf (ITCon i k s) = rnf3 i k s
    rnf (ITNum i) = rnf i
    rnf (ITStr s) = rnf s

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

cmpT :: IType -> IType -> Ordering
cmpT (ITForAll i1 _ t1) (ITForAll i2 _ t2) =  -- kind comparison skipped for speed
        case compare i1 i2 of
        EQ -> cmpT t1 t2
        o  -> o
cmpT (ITForAll _  _  _ ) _                   = LT

cmpT (ITAp _ _)          (ITForAll _  _  _)  = GT
cmpT (ITAp f1 a1)        (ITAp f2 a2)        =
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

-- An IType as a key of a map, a set or the equivalence classes.  Unlike
-- the ordering of IType, the ordering of the key includes binder kinds.
newtype TKey = TKey IType

unTKey :: TKey -> IType
unTKey (TKey t) = t

instance Eq TKey where
    a == b = compare a b == EQ

instance Ord TKey where
    compare (TKey a) (TKey b) =
        case compare a b of
          EQ -> compare (binderKinds a []) (binderKinds b [])
          o  -> o

binderKinds :: IType -> [IKind] -> [IKind]
binderKinds (ITForAll _ k t) ks = k : binderKinds t ks
binderKinds (ITAp f a) ks = binderKinds f (binderKinds a ks)
binderKinds _ ks = ks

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
iToCT = iToCTEnv (0 :: Int) M.empty
  where
    iToCTConcPoly d env payload =
        let (vs, d', env', afterForAll) = peelForAll d env payload
            (cpreds, bodyITy) = peelDicts d' env' afterForAll
            bodyCTy = iToCTEnv d' env' bodyITy
        in  if null vs && null cpreds
            then bodyCTy
            else mkTForall vs (CQType cpreds bodyCTy)
    peelForAll d e (ITForAll i ik rest) =
        let ck    = iToCK ik
            rawId = mkId noPosition (mkFString ("_itf#" ++ itos d))
            bvId  = if isBadId i then setBadId rawId else rawId
            bv    = TyVar bvId boundTyVarNo ck
            (bvs, d', e', body) = peelForAll (d + 1) (M.insert i bv e) rest
        in  (bv : bvs, d', e', body)
    peelForAll d e body = ([], d, e, body)
    peelDicts d e (ITAp (ITAp arr dTy) rest)
        | arr == itArrow
        , let dCTy = iToCTEnv d e dTy
        , (TCon (TyCon clsId _ (TIstruct SClass _)), args) <- splitTAp dCTy =
            let clsId' = if isTypeEqDictId clsId
                         then setIdPosition (getPosition clsId) idTypeEq
                         else clsId
                (ps, body) = peelDicts d e rest
            in  (CPred (CTypeclass clsId') args : ps, body)
    peelDicts _ _ body = ([], body)
    iToCTEnv d env (ITAp c@(ITCon ic _ _) arg)
        | ic == idConcPoly =
            TAp (iToCTEnv d env c) (iToCTConcPoly d env arg)
    iToCTEnv d env t0@(ITForAll {}) = iToCTConcPoly d env t0
    iToCTEnv d env (ITAp t1 t2) = TAp (iToCTEnv d env t1) (iToCTEnv d env t2)
    iToCTEnv _ env (ITVar i) =
        case M.lookup i env of
          Just bv -> TVar bv
          Nothing -> internalError ("IConv.iToCT: ITVar " ++ ppReadable i)
    iToCTEnv _ _ (ITCon i k s) = TCon (TyCon i (Just (iToCK k)) s)
    iToCTEnv _ _ (ITNum n) = TCon (TyNum n noPosition)
    iToCTEnv _ _ (ITStr s) = TCon (TyStr s noPosition)

iToCK :: IKind -> Kind
iToCK (IKStar) = KStar
iToCK (IKNum) = KNum
iToCK (IKStr) = KStr
iToCK (IKFun k1 k2) = Kfun (iToCK k1) (iToCK k2)
