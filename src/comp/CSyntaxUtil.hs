{-# LANGUAGE PatternGuards #-}
module CSyntaxUtil where

import CSyntax
import CType(getArrows, splitTAp, typeclassId, getTyVarId, isSynthTyVarId)
import PPrint(ppReadable)
import Error(internalError)
import FStringCompat(mkFString)
import Util(itos, stableOrdNub)
import PreIds
import IntLit
import Position
import Id
import Type
import Data.List(foldl')
import Data.Maybe
import qualified Data.Map as M
import qualified Data.Set as S

tMkTuple :: Position -> [CType] -> Type
tMkTuple pos [] = cTCon (setIdPosition pos idPrimUnit)
tMkTuple pos [t] = t
tMkTuple pos (t:ts) = tMkPair pos t (tMkTuple pos ts)

tMkPair :: Position -> Type -> Type -> Type
tMkPair pos t1 t2 = TAp (TAp (cTCon (setIdPosition pos idPrimPair)) t1) t2

tMkEitherTree :: Position -> [CType] -> Type
tMkEitherTree pos [] = error "Either with no options"
tMkEitherTree pos [t] = t
tMkEitherTree pos ts =
    tMkEither pos (tMkEitherTree pos $ take index ts) (tMkEitherTree pos $ drop index ts)
    where index = (length ts + 1) `div` 2

tMkEither :: Position -> Type -> Type -> Type
tMkEither pos t1 t2 = TAp (TAp (cTCon (setIdPosition pos idEither)) t1) t2

-- differs from tMkPair because the kind and other typeinfo is correct
mkPairType :: CType -> CType -> CType
mkPairType ft1 ft2 = TAp (TAp tPrimPair ft1) ft2

mkTuple :: Position -> [CExpr] -> CExpr
mkTuple pos [] = CStruct (Just True) (setIdPosition pos idPrimUnit) []
mkTuple pos [e] = e
mkTuple pos (e:es) = CBinOp e (setIdPosition pos idComma) (mkTuple pos es)

pMkTuple :: Position -> [CPat] -> CPat
pMkTuple pos [] = CPstruct (Just True) (setIdPosition pos idPrimUnit) []
pMkTuple pos [p] = p
pMkTuple pos (p:ps) = CPCon (setIdPosition pos idComma) [p, pMkTuple pos ps]

mkEitherTree :: Position -> Int -> Int -> CExpr -> CExpr
mkEitherTree pos 0 1 e = e
mkEitherTree pos i n e
  | i < leftSize = CCon idLeft  [mkEitherTree pos i leftSize e]
  | i < n        = CCon idRight [mkEitherTree pos (i - leftSize) rightSize e]
  | otherwise    = error $ "Index " ++ show i ++ " out of range for Either tree of size " ++ show n
  where leftSize = (n + 1) `div` 2
        rightSize = n `div` 2

pMkEitherTree :: Position -> Int -> Int -> CPat -> CPat
pMkEitherTree pos 0 1 e = e
pMkEitherTree pos i n e
  | i < leftSize = CPCon idLeft  [pMkEitherTree pos i leftSize e]
  | i < n        = CPCon idRight [pMkEitherTree pos (i - leftSize) rightSize e]
  | otherwise    = error $ "Index " ++ show i ++ " out of range for Either tree of size " ++ show n
  where leftSize = (n + 1) `div` 2
        rightSize = n `div` 2

isCPVar :: CPat -> Bool
isCPVar (CPVar _) = True
isCPVar _ = False

mkMaybe :: (Maybe CExpr) -> CExpr
mkMaybe Nothing = CCon idInvalid []
mkMaybe (Just e) = CCon idValid [e]

mkList :: Position -> [CExpr] -> CExpr
mkList pos [] = CCon (idNil pos) []
mkList pos (e:es) = CCon (idCons pos) [e, mkList pos es]

num_to_cliteral_at :: Integral n => Position -> n -> CLiteral
num_to_cliteral_at pos num = CLiteral pos $ LInt $ ilDec (toInteger num)

numLiteralAt :: Integral n => Position -> n -> CExpr
numLiteralAt pos num = CLit $ num_to_cliteral_at pos num

-- create a string literal at a given position
stringLiteralAt :: Position -> String -> CExpr
stringLiteralAt pos s = CLit $ CLiteral pos $ LString s

typeLiteral :: CType -> CExpr
typeLiteral t = cVApply idTypeOf [CHasType anyExpr (CQType [] t)]

posLiteral :: Position -> CExpr
posLiteral pos = CLit $ CLiteral pos LPosition

noRead :: CExpr -> CExpr
noRead e = (CApply (CVar idAsIfc) [e])

data SizeGuess = Guess CType
               | NoGuess
               | BadSize Integer Position
               | BadIndex Integer Position
-- A heuristic to guess the size of an e[h:l] expression.
guessBitSize :: CExpr -> CExpr -> SizeGuess
-- XXX This relies on Eq of CExpr to ignore positions
guessBitSize h l | h == l = Guess (TAp tBit (tOfSize 1 (getPosition h)))
guessBitSize (CLit (CLiteral pos (LInt hi))) (CLit (CLiteral pos' (LInt lo)))
    | ilValue hi < 0 = BadIndex (ilValue hi) pos
    | ilValue lo < 0 = BadIndex (ilValue lo) pos'
    | ilValue hi >= ilValue lo = Guess (TAp tBit (tOfSize (ilValue hi - ilValue lo + 1) pos))
    | otherwise = BadSize (ilValue hi - ilValue lo + 1) pos
guessBitSize (CBinOp x plus (CLit (CLiteral pos (LInt hi)))) x'
    | plus == idPlus, x == x' =
        if ilValue hi >= 0 then
            Guess (TAp tBit (tOfSize (ilValue hi + 1) pos))
        else BadSize (ilValue hi + 1) pos
guessBitSize (CBinOp x  plus  (CLit (CLiteral pos (LInt hi))))
             (CBinOp x' plus' (CLit (CLiteral   _ (LInt lo))))
    | plus == idPlus, x == x', plus' == idPlus =
        if ilValue hi >= ilValue lo then
            Guess (TAp tBit (tOfSize (ilValue hi - ilValue lo + 1) pos))
        else BadSize (ilValue hi - ilValue lo + 1) pos
guessBitSize x (CBinOp x' minus (CLit (CLiteral pos (LInt hi))))
    | x == x', minus == idMinus =
        if ilValue hi >= 0 then
            Guess (TAp tBit (tOfSize (ilValue hi + 1) pos))
        else BadSize (ilValue hi + 1) pos
guessBitSize (CBinOp x  minus  (CLit (CLiteral pos (LInt lo))))
             (CBinOp x' minus' (CLit (CLiteral   _ (LInt hi))))
    | minus == idMinus, x == x', minus' == idMinus =
       if ilValue hi >= ilValue lo then
           Guess (TAp tBit (tOfSize (ilValue hi - ilValue lo + 1) pos))
       else BadSize (ilValue hi - ilValue lo + 1) pos
guessBitSize (CBinOp x  plus  (CLit (CLiteral pos (LInt hi))))
             (CBinOp x' minus (CLit (CLiteral   _ (LInt lo))))
    | plus == idPlus, x == x', minus == idMinus =
        if (ilValue hi + ilValue lo) >= 0 then
            Guess (TAp tBit (tOfSize (ilValue hi + ilValue lo + 1) pos))
        else BadSize (ilValue hi + ilValue lo + 1) pos
guessBitSize _ _ = NoGuess

mkNameExprAt :: Position -> Id -> CExpr
mkNameExprAt pos i = (CApply (CVar (idPrimGetNameAt pos)) [CVar i])

mkNameExpr :: Id -> CExpr
mkNameExpr i = mkNameExprAt (getPosition i) i

applyToCExprIds :: (Id -> Id) -> CExpr -> CExpr
applyToCExprIds f (CApply x y) =  (CApply (applyToCExprIds f x) (map (applyToCExprIds f) y))
applyToCExprIds f (CVar id) = (CVar (f id))
applyToCExprIds f c = c

-- isEnum: checks if a data declaration creates an enumeration
-- (based on the original constructors):
-- if the tags have no arguments, it's an enum type
isEnum :: COSummands -> Bool
isEnum = all (\cos -> null (cos_arg_types cos) &&
                      maybe True storesNothing (cos_con_type cos))
  where
    -- A constructor that is declared with a signature stores nothing when
    -- the signature has no context and its result is the type applied to
    -- distinct type variables.
    storesNothing (CQType ps t) =
        let args = snd (splitTAp (snd (getArrows t)))
            vars = [ v | TVar (TyVar v _ _) <- args ]
        in  null ps && length vars == length args &&
            S.size (S.fromList vars) == length vars

-- Simultaneous GADT/existential constructor encoding for `data T vs where`.
encodeWhereData :: Bool -> Bool -> IdK -> [Id] -> [([Id], CQType)] -> [CTypeclass] -> [CDefn]
encodeWhereData emitStructs vis tik vs rawSummands derivs =
    Cdata { cd_visible = vis
          , cd_name = tik
          , cd_type_vars = vs
          , cd_original_summands = origSummands
          , cd_internal_summands = internalSummands
          , cd_derivings = derivs
          }
    : (if emitStructs then concat structDefss else [])
  where
    ti = iKName tik
    headerSet = S.fromList vs

    collectTyVarIds :: CType -> [Id]
    collectTyVarIds t0 = go t0 []
      where
        go (TVar (TyVar u _ _)) acc = u : acc
        go (TAp f a) acc = go f (go a acc)
        go (TForall bvs (CQType ps b)) acc =
            let bvSet = S.fromList (map getTyVarId bvs)
                inner = foldr (\(CPred _ ts) r -> foldr go r ts) (go b []) ps
            in  foldr (\u r -> if S.member u bvSet then r else u : r) acc inner
        go _ acc = acc

    collectPredVars :: CPred -> [Id]
    collectPredVars (CPred _ ts) = foldr (\t acc -> collectTyVarIds t ++ acc) [] ts

    substTypeIds :: M.Map Id CType -> CType -> CType
    substTypeIds mp t@(TVar (TyVar u _ _)) = M.findWithDefault t u mp
    substTypeIds mp (TAp f a) = TAp (substTypeIds mp f) (substTypeIds mp a)
    substTypeIds mp (TForall bvs (CQType ps b)) =
        let mp' = foldl' (\m bv -> M.delete (getTyVarId bv) m) mp bvs
        in  TForall bvs (CQType (map (substPredIds mp') ps) (substTypeIds mp' b))
    substTypeIds _ t = t

    substPredIds :: M.Map Id CType -> CPred -> CPred
    substPredIds mp (CPred tc ts) = CPred tc (map (substTypeIds mp) ts)

    freshTmpId :: Int -> Id -> Id
    freshTmpId idx orig =
        let base = mkId (getPosition orig)
                        (mkFString ("_gadt#" ++ itos idx ++ "_" ++ getIdBaseString orig))
        in  if isBadId orig then setBadId base else base

    freshDisjointId :: S.Set Id -> Id -> Id
    freshDisjointId used orig
        | not (S.member orig used) = orig
        | otherwise = pick (0 :: Int)
      where
        pick n =
            let cand0 = mkId (getPosition orig)
                             (mkFString (getIdBaseString orig ++ "_ex" ++ itos n))
                cand  = if isBadId orig then setBadId cand0 else cand0
            in  if S.member cand used then pick (n + 1) else cand

    encodeOne :: ([Id], CQType) -> (COriginalSummand, (([Id], CType), [CDefn]))
    encodeOne ([], _) = internalError "CSyntaxUtil.encodeWhereData: empty constructor names"
    encodeOne (cns@(first_cn : _), cqt@(CQType origPreds origTy)) =
        let (valArgTys0, retTy0) = getArrows origTy
            (retHead, retArgs0) = splitTAp retTy0
            origSummandBad =
                COriginalSummand { cos_names = cns
                                 , cos_arg_types = map (CQType []) valArgTys0
                                 , cos_field_names = Nothing
                                 , cos_tag_encoding = Nothing
                                 , cos_con_type = Just cqt
                                 , cos_vta_ids = Nothing
                                 }
            validHead =
                case retHead of
                  TCon (TyCon hId _ _) -> unQualId hId == unQualId ti && length retArgs0 == length vs
                  _ -> False
        in  if not validHead
            then (origSummandBad, ((cns, cTCon idPrimUnit), []))
            else
              let baseIds = collectTyVarIds origTy
                  predIds = concatMap collectPredVars origPreds
                  sigVars = stableOrdNub
                      (concatMap collectTyVarIds valArgTys0 ++
                       predIds ++
                       concatMap collectTyVarIds retArgs0)
                  tmpPairs = [ (u, freshTmpId k u) | (k, u) <- zip [0..] sigVars ]
                  toTmpId  = M.fromList tmpPairs
                  toTmpMap = M.fromList [ (u, cTVar uTmp) | (u, uTmp) <- tmpPairs ]
                  tmpToOrig = M.fromList [ (uTmp, u) | (u, uTmp) <- tmpPairs ]
                  valArgTys1 = map (substTypeIds toTmpMap) valArgTys0
                  origPreds1 = map (substPredIds toTmpMap) origPreds
                  retArgs1   = map (substTypeIds toTmpMap) retArgs0

                  scanIdx (selSet, idAcc, eqAcc) (vHdr, idxTy) =
                      case idxTy of
                        TVar (TyVar uTmp _ _) | not (S.member uTmp selSet) ->
                            (S.insert uTmp selSet, (uTmp, vHdr) : idAcc, eqAcc)
                        _ ->
                            let eqP = CPred (CTypeclass (setIdPosition (getPosition idxTy) idTypeEq))
                                            [cTVar vHdr, idxTy]
                            in  (selSet, idAcc, eqP : eqAcc)
                  (_, hdrIdList, revIdxEqs1) =
                      foldl' scanIdx (S.empty, [], []) (zip vs retArgs1)
                  hdrIdMap   = M.fromList hdrIdList
                  hdrSubMap  = M.fromList [ (uTmp, cTVar vHdr) | (uTmp, vHdr) <- hdrIdList ]
                  valArgTys2 = map (substTypeIds hdrSubMap) valArgTys1
                  origPreds2 = map (substPredIds hdrSubMap) origPreds1
                  indexEqs2  = map (substPredIds hdrSubMap) (reverse revIdxEqs1)

                  rawRemTmpVars =
                      [ uTmp
                      | uTmp <- stableOrdNub
                          (concatMap collectTyVarIds valArgTys2 ++
                           concatMap collectPredVars indexEqs2 ++
                           concatMap collectPredVars origPreds2)
                      , not (S.member uTmp headerSet) ]
                  remTmpVars = filter (not . isBadId) rawRemTmpVars ++ filter isBadId rawRemTmpVars
                  allocExist (used, accIdMap, accMap, accIds) uTmp =
                      let origU = M.findWithDefault uTmp uTmp tmpToOrig
                          exId  = freshDisjointId used origU
                          accIdMap' = M.insert uTmp exId accIdMap
                          accMap'   = M.insert uTmp (cTVar exId) accMap
                      in  -- foldl' evaluates the tuple only
                          accIdMap' `seq` accMap' `seq`
                          (S.insert exId used, accIdMap', accMap', exId : accIds)
                  (_, exIdMap, exSubMap, revExistIds) =
                      foldl' allocExist (headerSet, M.empty, M.empty, []) remTmpVars
                  ce_exist   = reverse revExistIds
                  valArgTys3 = map (substTypeIds exSubMap) valArgTys2
                  ce_evidence = map (substPredIds exSubMap) (indexEqs2 ++ origPreds2)
                  userVisIds =
                      stableOrdNub
                        ([ u | u <- baseIds, not (isSynthTyVarId u) ] ++
                         [ u | u <- predIds, not (isSynthTyVarId u) ])
                  resolveTarget u =
                      case M.lookup u toTmpId of
                        Just uTmp ->
                          case M.lookup uTmp hdrIdMap of
                            Just vHdr -> vHdr
                            Nothing ->
                              case M.lookup uTmp exIdMap of
                                Just exId -> exId
                                Nothing ->
                                  internalError ("CSyntaxUtil.encodeWhereData: unmapped existential: " ++
                                                 ppReadable u)
                        Nothing ->
                          internalError ("CSyntaxUtil.encodeWhereData: unmapped variable: " ++
                                         ppReadable u)
                  vtaIds = map resolveTarget userVisIds
                  origSummand =
                      COriginalSummand { cos_names = cns
                                       , cos_arg_types = map (CQType []) valArgTys3
                                       , cos_field_names = Nothing
                                       , cos_tag_encoding = Nothing
                                       , cos_con_type = Just cqt
                                       , cos_vta_ids = Just vtaIds
                                       }

                  mkPlainCTik =
                      case tik of
                        IdK tId      -> IdK (mkTCId tId first_cn)
                        IdKind tId k -> IdKind (mkTCId tId first_cn) k
                        IdPKind _ _  -> internalError "CSyntaxUtil.encodeWhereData: partial kind"
              in  if null ce_exist && null ce_evidence
                  then
                    let userFs = zipWith (\fid t -> (setIdPosition (getPosition t) fid, CQType [] t))
                                         tupleIds valArgTys3
                        (tdef, argTy) =
                            case userFs of
                              [] -> ([], cTCon idPrimUnit)
                              [(_, CQType [] singleTy)] -> ([], singleTy)
                              _ ->
                                let ctik = mkPlainCTik
                                    cfields =
                                      [ CField { cf_name = fnm
                                               , cf_pragmas = Nothing
                                               , cf_orig_type = Nothing
                                               , cf_default = []
                                               , cf_type = fty }
                                      | (fnm, fty) <- userFs ]
                                in  ([Cstruct True (SDataCon ti False Nothing) ctik vs cfields derivs],
                                     foldl TAp (cTCon (iKName ctik)) (map cTVar vs))
                    in  (origSummand, ((cns, argTy), tdef))
                  else
                    let ctik = if null ce_exist then mkPlainCTik else IdK (mkTCId ti first_cn)
                        allStructVars = vs ++ ce_exist
                        mkEvField idx (CPred tc pArgs) =
                            let pos = getPosition tc
                                evName = setInternal (mkId pos (mkFString ("_ev" ++ itos idx)))
                                evTy = cTApplys (cTCon (typeclassId tc)) pArgs
                            in  CField { cf_name = evName
                                       , cf_pragmas = Nothing
                                       , cf_orig_type = Nothing
                                       , cf_default = []
                                       , cf_type = CQType [] evTy }
                        mkUserField fid valTy =
                            CField { cf_name = setIdPosition (getPosition valTy) fid
                                   , cf_pragmas = Nothing
                                   , cf_orig_type = Nothing
                                   , cf_default = []
                                   , cf_type = CQType [] valTy }
                        evFields   = zipWith mkEvField [1 :: Int ..] ce_evidence
                        userFields = zipWith mkUserField tupleIds valArgTys3
                        subType    = SDataCon ti False (Just (length ce_evidence))
                        payloadDef = Cstruct True subType ctik allStructVars (evFields ++ userFields) []
                        payloadTy  = foldl TAp (cTCon (iKName ctik)) (map cTVar allStructVars)
                    in  (origSummand, ((cns, payloadTy), [payloadDef]))

    (origSummands, conAndDefs) = unzip (map encodeOne rawSummands)
    (csPairs, structDefss) = unzip conAndDefs
    internalSummands =
        [ CInternalSummand { cis_names = cns
                           , cis_arg_type = typ
                           , cis_tag_encoding = tag_num }
        | ((cns, typ), tag_num) <- zip csPairs [0..] ]

-- does a data declaration have contiguous tags?
contiguousTags :: [CInternalSummand] -> Bool
contiguousTags = is_contiguous_seq . (map cis_tag_encoding)

-- is_contiguous_seq: checks if a numeric sequence [0..] is contiguous
is_contiguous_seq :: (Eq n, Num n) => [n] -> Bool
is_contiguous_seq [0] = True
is_contiguous_seq (0:1:rest) =
    let check_diff Nothing _ = Nothing
        check_diff (Just current) next | next - current == 1 = Just next
                                       | otherwise = Nothing
    in  isJust (foldl check_diff (Just 1) rest)
is_contiguous_seq _ = False
