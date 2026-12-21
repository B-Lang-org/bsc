module APrims(evalAExprToInteger, evalPrim, getOpSizes) where

import PPrint(ppReadable)
import ASyntax
import ASyntaxUtil
import Prim
import IntLit(IntLit(..))
import Util(separate)
import Error(ErrMsg)
import ErrorUtil(internalError)

-- import Debug.Trace


-- This is an evaluation function for AExprs on Integers.
-- It takes a value function which tries to determine an Integer
-- value for an identifier, and expression function which tries to find
-- an expression to compute the value for an identifier, and a method
-- function which gives a list of identifiers to look in for the value
-- of the method.  The function is quite limited and will return a
-- Left String containing a failure message in many cases.
evalAExprToInteger :: (AId -> Maybe Integer) -> (AId -> Maybe AExpr) ->
                      ((AId,AId) -> [AId]) ->
                      AExpr -> Either String Integer
evalAExprToInteger _ _ _ (ASInt _ _ lit) = Right (ilValue lit)
evalAExprToInteger valfn exprfn methfn (ASDef _ i) =
    case (valfn i) of
      (Just n) -> Right n
      Nothing  -> -- def value is not available, so attempt
                  -- to reconstruct it from its AExpr
                  case (exprfn i) of
                    (Just e) -> evalAExprToInteger valfn exprfn methfn e
                    Nothing  -> Left $ "unable to determine value of: " ++ (ppReadable i)
evalAExprToInteger valfn exprfn methfn e@(APrim _ _ op args) =
    let (errs,vs) = separate $ map (evalAExprToInteger valfn exprfn methfn) args
    in if (null errs)
       then case getOpSizes op e of
              Just ss -> evalPrim op ss vs
              Nothing -> Left $ "evalAExprToInteger: symbolic size in " ++ (ppReadable e)
       else Left $ unlines errs
evalAExprToInteger valfn exprfn methfn e@(AMethCall t oid mid []) =
    let alts = [ ASDef t i | i <- methfn (oid,mid) ]
    in case (separate $ map (evalAExprToInteger valfn exprfn methfn) alts) of
         ([],(ok:_)) -> Right ok
         ([],[])     -> Left $ "Unable to resolve value of " ++ (ppReadable e)
         (errs,_)    -> Left $ unlines errs
evalAExprToInteger _ _ _ e = Left $ "evalAExprToInteger: cannot handle expression " ++
                                    (ppReadable e)

-- utilities for working with the return of primInts
use :: (a -> b) -> (Maybe (Either ErrMsg a)) -> PrimOp -> (Either String b)
use fn (Just (Right x)) _  = Right (fn x)
use _  (Just (Left s))  _  = Left (show s)
use _  Nothing          op = Left $ "evalPrim: no primitive function available for " ++ (show op)

asBool :: Bool -> Integer
asBool b = if b then 1 else 0

asInteger :: Integer -> Integer
asInteger = id

-- Select the return type based on the PrimOp
evalPrim :: PrimOp -> [Integer] -> [Integer] -> Either String Integer
evalPrim op ss vs | op `elem` boolOps
                  = use asBool (primResult op ss (map I vs)) op
evalPrim op ss vs = use asInteger (primResult op ss (map I vs)) op

-- See Prim.hs::evalIntPrimToBool
boolOps :: [PrimOp]
boolOps = [ PrimEQ, PrimEQ3, PrimULE, PrimULT, PrimSLE, PrimSLT
          , PrimBNot, PrimBAnd, PrimBOr
          , PrimIntegerEQ, PrimIntegerLE, PrimIntegerLT
          ]

-- An unused size, which will generate an error if it is ever actually used
unused :: Integer
unused = internalError "APrims: size parameter used unexpectedly"

-- Get the list of concrete size parameters needed to evaluate a primitive.
-- These must match the patterns in Prim.hs. Returns Nothing if any required
-- width is symbolic or the argument count does not match.
getOpSizes :: PrimOp -> AExpr -> Maybe [Integer]
getOpSizes PrimMul     e = (\s -> [unused, unused, s]) <$> sz e
getOpSizes PrimQuot    e = (\s -> [s, unused]) <$> sz e
getOpSizes PrimRem     e = (\s -> [unused, s]) <$> sz e
getOpSizes PrimSL      e = (\s -> [s, unused]) <$> sz e
getOpSizes PrimSRL     e = (\s -> [s, unused]) <$> sz e
getOpSizes PrimSRA     e = (\s -> [s, unused]) <$> sz e
getOpSizes PrimZeroExt _ = Just [unused, unused, unused]
getOpSizes PrimSignExt (APrim _ ty _ [a]) =
    (\s1 s2 -> [unused, s1, s2]) <$> sz a <*> sz ty
getOpSizes PrimTrunc   e = (\s -> [unused, s, unused]) <$> sz e
getOpSizes PrimExtract (APrim _ ty _ [a, _, _]) =
    (\s1 s2 -> [s1, unused, s2]) <$> sz a <*> sz ty
getOpSizes PrimConcat  (APrim _ ty _ [a, b]) =
    (\s1 s2 s3 -> [s1, s2, s3]) <$> sz a <*> sz b <*> sz ty
getOpSizes PrimSelect  _ = internalError "APrims: PrimSelect should not occur"
getOpSizes op (APrim _ _ _ (a:_))
    | op `elem` [PrimEQ, PrimEQ3, PrimULE, PrimULT, PrimSLE, PrimSLT] =
        (:[]) <$> sz a
getOpSizes _           e = (:[]) <$> sz e

sz :: ATypeC a => a -> Maybe Integer
sz = concreteSize . aSize

