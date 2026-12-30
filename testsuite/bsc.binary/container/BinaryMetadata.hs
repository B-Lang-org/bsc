-- Semantic equality ignores source metadata that a binary round trip must keep.
module Main (main) where

import Control.Monad (forM_, unless, when)
import qualified Data.ByteString.Lazy as BL

import BinData (Bin, decodeStrict, encodeIO, encodeV2, encodeV2NoMemo)
import CType (Type(..), TyCon(..), TyVar(..), TISort(..), Kind(..), StructSubType(..))
import FStringCompat (mkFString)
import Id (Id, IdProp(..), getIdPosition, getIdProps, mkId, setIdProps)
import Position (Position(..), noPosition)
import Pragma (IfcPragma(..))

checkField :: Bin a => String -> (Bool -> a) -> (a -> Maybe Bool) -> IO ()
checkField name wrap project = do
  let checkOne (fmt, writer) =
        forM_ [False, True] $ \first -> do
          let xs = (wrap first, wrap (not first), wrap first)
              expected = map Just [first, not first, first]
              observe (a, b, c) = map project [a, b, c]
          unless (observe xs == expected) $ fail ("invalid fixture " ++ name)
          bytes <- writer xs
          when (fmt == "v2") $ do
            plain <- encodeV2NoMemo xs
            unless (bytes == plain) $ putStrLn ("memo changed bytes for " ++ name)
          let after = observe (decodeStrict (BL.toStrict bytes))
          unless (after == expected) $
            putStrLn (name ++ " " ++ fmt ++ " " ++ show expected ++ " -> " ++ show after)
  mapM_ checkOne [("bo", encodeIO), ("v2", encodeV2), ("nomemo", encodeV2NoMemo)]

check :: Bin a => String -> (Position -> a) -> (a -> Maybe Position) -> IO ()
check name wrap project =
  checkField name (wrap . Position (mkFString "Origin.bs") 7 12)
                  (fmap pos_is_stdlib . project)

ident :: Position -> Id
ident p = mkId p (mkFString "x")

inline, joined :: Position -> Id
inline p = setIdProps (ident noPosition) [IdPInlinedPositions [p]]
joined p = setIdProps (ident noPosition) [IdP_TypeJoin (ident noPosition) (ident p)]

marked :: Bool -> Id
marked b =
  let flag = if b then IdP_keep else IdP_hide
      child = setIdProps (ident noPosition) [flag]
  in setIdProps (ident noPosition) [IdP_TypeJoin child (ident noPosition)]

unInline, unJoined :: Id -> Maybe Position
unInline i = case getIdProps i of
  [IdPInlinedPositions [p]] -> Just p
  _ -> Nothing
unJoined i = case getIdProps i of
  [IdP_TypeJoin _ b] -> Just (getIdPosition b)
  _ -> Nothing

unMarked :: Id -> Maybe Bool
unMarked i = case getIdProps i of
  [IdP_TypeJoin a _] -> case getIdProps a of
    [IdP_keep] -> Just True
    [IdP_hide] -> Just False
    _ -> Nothing
  _ -> Nothing

-- Each new synonym has two references to the same child. Its key must
-- preserve the leaf's position without duplicating the whole subtree.
checkTower :: IO ()
checkTower = do
  let pair = TCon (TyCon (mkId noPosition (mkFString "P"))
                         (Just (Kfun KStar (Kfun KStar KStar))) TIabstract)
      leaf b = TCon (TyCon (ident (Position (mkFString "Leaf.bs") 3 7 b))
                           (Just KStar) TIabstract)
      node t i = let name = mkId noPosition (mkFString ("Pair" ++ show i))
                 in TCon (TyCon name (Just KStar) (TItype 0 (TAp (TAp pair t) t)))
      tower b = foldl node (leaf b) [1 .. 28 :: Int]
      flag (TCon (TyCon _ _ (TItype _ (TAp _ t)))) = flag t
      flag (TCon (TyCon i _ TIabstract)) = Just (pos_is_stdlib (getIdPosition i))
      flag _ = Nothing
      input = (tower False, tower True, tower False)
  bytes <- encodeIO input
  let (a, b, c) = decodeStrict (BL.toStrict bytes)
  unless (map flag [a, b, c] == map Just [False, True, False]) $
    fail "shared synonym changed its leaf"

main :: IO ()
main = do
  checkTower
  check "position" id Just
  check "id" ident (Just . getIdPosition)
  check "inline" inline unInline
  check "join" joined unJoined
  checkField "properties" marked unMarked
  check "TyCon" (\p -> TCon (TyCon (joined p) (Just KStar) TIabstract))
    (\t -> case t of TCon (TyCon i _ _) -> unJoined i; _ -> Nothing)
  check "TVar" (\p -> TVar (TyVar (inline p) 0 KStar))
    (\t -> case t of TVar (TyVar i _ _) -> unInline i; _ -> Nothing)
  check "TyNum" (TCon . TyNum 5)
    (\t -> case t of TCon (TyNum _ p) -> Just p; _ -> Nothing)
  check "TyStr" (TCon . TyStr (mkFString "hello"))
    (\t -> case t of TCon (TyStr _ p) -> Just p; _ -> Nothing)
  check "TGen" (\p -> TGen p 1)
    (\t -> case t of TGen p _ -> Just p; _ -> Nothing)
  let owner = mkId noPosition (mkFString "T")
      ty s = TCon (TyCon owner Nothing s)
  check "TIdata" (\p -> ty (TIdata [ident p] True))
    (\t -> case t of TCon (TyCon _ _ (TIdata [i] _)) -> Just (getIdPosition i); _ -> Nothing)
  check "TIatf" (\p -> ty (TIatf (joined p) [0] 1))
    (\t -> case t of TCon (TyCon _ _ (TIatf i _ _)) -> unJoined i; _ -> Nothing)
  check "TItype" (\p -> ty (TItype 0 (TCon (TyNum 5 p))))
    (\t -> case t of TCon (TyCon _ _ (TItype _ (TCon (TyNum _ p)))) -> Just p; _ -> Nothing)
  check "SInterface" (\p -> ty (TIstruct (SInterface [PIArgNames [ident p]]) []))
    (\t -> case t of
        TCon (TyCon _ _ (TIstruct (SInterface [PIArgNames [i]]) _)) -> Just (getIdPosition i)
        _ -> Nothing)
  check "SDataCon" (\p -> ty (TIstruct (SDataCon (ident p) True) []))
    (\t -> case t of
        TCon (TyCon _ _ (TIstruct (SDataCon i _) _)) -> Just (getIdPosition i)
        _ -> Nothing)
  check "SPolyWrap" (\p -> ty (TIstruct (SPolyWrap owner (Just (ident p)) owner) []))
    (\t -> case t of
        TCon (TyCon _ _ (TIstruct (SPolyWrap _ (Just i) _) _)) -> Just (getIdPosition i)
        _ -> Nothing)
  check "fields" (\p -> ty (TIstruct SStruct [ident p]))
    (\t -> case t of TCon (TyCon _ _ (TIstruct SStruct [i])) -> Just (getIdPosition i); _ -> Nothing)
  let synonym b = ty (TItype 1 (TVar (TyVar owner 0 (if b then KNum else KStar))))
  checkField "kind" synonym
    (\t -> case t of
        TCon (TyCon _ _ (TItype _ (TVar (TyVar _ _ k)))) -> Just (k == KNum)
        _ -> Nothing)
  putStrLn "done"
