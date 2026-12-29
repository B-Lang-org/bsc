-- Simplify lifted dicts so they can be inlined by isimplify
module ISimpDicts(iSimpDicts) where

import qualified Data.Map as M

import ISyntax
import ISyntaxSubst
import ISyntaxUtil
import Id
import IOUtil(progArgs)
import PPrint(ppReadable)
import Util(tracep)

trace_simp_dicts :: Bool
trace_simp_dicts = "-trace-simp-dicts" `elem` progArgs

-- Expand lifted dictionary CAFs to manifest ICTuple form
-- This enables ISimplify to inline them efficiently


-- Also returns the simplified bodies (before fixUp) of the defs that
-- simpDict can change, from which ISimplify builds the sets of its
-- self-reference memo.  The body of any other def is left as it was,
-- so its references are those of the body fixupDefs wired.
iSimpDicts :: IPackage a -> (IPackage a, M.Map Id (IExpr a))
iSimpDicts pkg@(IPackage { ipkg_defs = ds }) = (pkg { ipkg_defs = ds'' }, md)
  where ds' = map simpDict ds
        m = M.fromList [ (i, e') | IDef i _ e' _ <- ds' ]
        md = M.fromList [ (i, e') | IDef i t e' _ <- ds', isSimpDictDef i t ]
        ds'' = iDefsMap (fixUp m) ds'

-- the defs that simpDict rewrites
isSimpDictDef :: Id -> IType -> Bool
isSimpDictDef i t = isLiftedDict i || itIsDictType t

simpDict :: IDef a -> IDef a
simpDict (IDef i t e ps)
  | isSimpDictDef i t = IDef i t e'' ps
      where e' = simpExpr e
            isTuple = case e' of
                        ICon _ (ICTuple { }) -> True
                        IAps (ICon _ (ICTuple { })) _ _ -> True
                        _ -> False
            e'' = if isTuple
                  then tracep trace_simp_dicts ("Reduced to an ICTuple: " ++ ppReadable i) $ e'
                  else tracep trace_simp_dicts ("Did not reduce to an ICTuple: " ++ ppReadable i ++ "\n" ++ ppReadable e' ++ "\n" ++ show e') e'
simpDict def = def

-- Check if this is any dictionary-related definition
isDictDef :: Id -> Bool
isDictDef i = hasIdProp i IdPDict

simpExpr :: IExpr a -> IExpr a
simpExpr (ILAM i k e) = ILAM i k $ simpExpr e
simpExpr (ILam i t e) = ILam i t $ simpExpr e
simpExpr (IAps (ICon i (ICDef _ f)) ts es)
  | isDictDef i = simpAp f ts es
simpExpr (IAps f ts es) = simpAp f ts es
simpExpr e = e

simpAp :: IExpr a -> [IType] -> [IExpr a] -> IExpr a
simpAp (ILAM i _ e) (t:ts) es = simpAp (etSubst i t e) ts es
simpAp (ILam i _ b) [] (e:es) = simpAp (eSubst i e b) [] es
simpAp f [] [] = case f of
                   IAps f' ts es -> simpAp f' ts es
                   _ -> f
simpAp f ts es = IAps f ts es

-- Fix up ICDef nodes to point to definitions in the map (like fixUpDefs in ISimplify)
fixUp :: M.Map Id (IExpr a) -> IExpr a -> IExpr a
fixUp m (ILam i t e) = ILam i t (fixUp m e)
fixUp m (ILAM i k e) = ILAM i k (fixUp m e)
fixUp m (IAps f ts es) = IAps (fixUp m f) ts (map (fixUp m) es)
fixUp m (ICon i (ICDef t d)) = ICon i (ICDef t (M.findWithDefault d i m))
fixUp _ e = e
