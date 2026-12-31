module IInline(iInline, iSortDs) where
import Control.Monad.ST()
import Data.Array.ST(newArray, readArray, runSTUArray, writeArray)
import Data.Array.Unboxed(UArray, (!))
import qualified Data.Map as M
import qualified Data.Map.Strict as MS
import SCC(tsort)
import PPrint
import ErrorUtil
import Id
import ISyntax
import ISyntaxUtil(irulesMap, iDefsMap)
import IInlineUtil(iSubst, iSubstIfc, DefSubst(..), iSubstDefs)
import Prim
import Data.Maybe(catMaybes)
-- import Debug.Trace(trace)


iInline :: Bool -> IModule a -> IModule a
iInline inlSimp = iInline1 . iInlineS inlSimp -- . iSortDs
--iInline inlSimp = iInlineAll

-- Sort definitions in dependency order
iSortDs :: IModule a -> IModule a
iSortDs imod@(IModule { imod_local_defs = ds }) =
    let g = [(i, fdVars e) | IDef i _ e _ <- ds ]
        m = M.fromList [(i, d) | d@(IDef i _ _ _) <- ds]
        get i = case M.lookup i m of
                Nothing -> internalError ("iSortDs: lookup: " ++ ppReadable i)
                Just d -> d
        ds' = case tsort g of
                Left iss -> internalError ("iSortDs: cyclic definition: " ++ ppReadable iss)
                Right is -> map get is
    in  imod { imod_local_defs = ds' }


-- Inline definitions that are simple
iInlineS :: Bool -> IModule a -> IModule a
iInlineS False m = m
iInlineS True imod@(IModule { imod_local_defs = ds,
                              imod_rules      = rs,
                              imod_interface  = ifc}) =
    let smap = M.fromList [ (i, iSubst smap dmap e) | IDef i _ e _ <- ds, not (isKeepId i), simple e ]
        ds' = iDefsMap (iSubst smap dmap) ds
        dmap = M.fromList [ (i, e) | IDef i t e _ <- ds' ]
        ifc' = map (iSubstIfc smap dmap) ifc
        rs' = irulesMap (iSubst smap dmap) rs
        state_vars' = [ (name, sv { isv_iargs = es' })
                      | (name, sv@(IStateVar { isv_iargs = es }))
                            <- imod_state_insts imod,
                        let es' = map (iSubst smap dmap) es ]
        -- concatenation and bit selection are just wires, inline them
        -- this is to improve the performance of the ITransform pass
        -- ITransform should re-CSE anything that it does not simplify
        simple (IAps (ICon _ (ICPrim _ PrimConcat)) _ [e1, e2]) = simple e1 && simple e2
        simple (IAps (ICon _ (ICPrim _ PrimSelect)) _ [e]) = simple e
        simple (IAps (ICon _ (ICPrim _ PrimExtract)) _ [e1,e2,e3]) = simple e1 && simple e2 && simple e3
        -- boolean expressions are just gates, inline them
        simple (IAps (ICon _ (ICPrim _ PrimBAnd)) _ [e1, e2]) = simple e1 && simple e2
        simple (IAps (ICon _ (ICPrim _ PrimBOr)) _ [e1, e2]) = simple e1 && simple e2
        simple (IAps (ICon _ (ICPrim _ PrimBNot)) _ [e]) = simple e
        -- these are noops, inline them
        simple (ICon _ (ICMethArg { })) = True
        simple (ICon _ (ICModPort { })) = True
        simple (ICon _ (ICModParam { })) = True
        simple (ICon _ (ICStateVar { })) = True
        simple (ICon _ (ICValue { })) = True
        simple (ICon _ (ICInt { })) = True
        simple (ICon _ (ICReal { })) = True
        --
        simple _ = False

    in  imod { imod_local_defs  = ds',
               imod_rules       = rs',
               imod_interface   = ifc',
               imod_state_insts = state_vars' }

ruleVars :: IRules a -> [Id]
ruleVars (IRules sps rs) = concatMap leafVars rs
    where leafVars r = iValVars (irule_pred r) ++ iValVars (irule_body r)

varVars :: (a, IStateVar b) -> [Id]
varVars (_, IStateVar { isv_iargs = es }) =
        let vs = concatMap iValVars es
        in  vs ++ vs                -- XXX

-- Inline definitions used once
iInline1 :: IModule a -> IModule a
iInline1 = iInlineUseLimit 1

-- iInlineAll :: IModule a -> IModule a
-- iInlineAll = iInlineUseLimit 100000

iInlineUseLimit :: Int -> IModule a -> IModule a
iInlineUseLimit use_limit
                imod@(IModule { imod_state_insts = itvs,
                                imod_local_defs  = ds,
                                imod_rules       = rs,
                                imod_interface   = ifc }) =
    let -- the references from outside the defs
        roots = concat [ iValVars e | IEFace _ _ (Just (e, _)) _ _ _ <- ifc ]
                ++ ruleVars rs
                ++ concatMap varVars itvs
                ++ concatMap ruleVars (catMaybes [ mrs | IEFace _ _ _ mrs _ _ <- ifc ])
                ++ [ i | IDef i _ _ _ <- ds, keepEvenUnused i ]
        keepEvenUnused i = hasIdProp i IdP_keepEvenUnused
        defs = M.fromList [ (i, NumDef n e) | (n, IDef i _ e _) <- zip [0..] ds ]
        uses = countUses (length ds) defs roots
        -- A def stays if it is used and has to be kept or is used too often.
        -- The references to any other def become its expression.
        stays i n = let u = uses ! n
                    in  u > use_limit || (u > 0 && isKeepId i) || keepEvenUnused i
        subst = MS.mapWithKey (\ i (NumDef n e) ->
                                   let e' = iSubstDefs subst e
                                   in  if stays i n then Ref e' else Inline e')
                              defs
        sub = iSubstDefs subst
        ds' = [ IDef i t e' ps | IDef i t _ ps <- ds, Just (Ref e') <- [M.lookup i subst] ]
        ifc' = [ ie { ief_value = fmap (\ (e, t) -> (sub e, t)) (ief_value ie),
                      ief_body  = fmap (irulesMap sub) (ief_body ie) }
               | ie <- ifc ]
        rs' = irulesMap sub rs
        itvs' = [ (i, sv { isv_iargs = map sub (isv_iargs sv) }) | (i, sv) <- itvs ]
    in  imod { imod_local_defs  = ds',
               imod_rules       = rs',
               imod_interface   = ifc',
               imod_state_insts = itvs' }

-- a def's position in the def list and its expression
data NumDef a = NumDef !Int (IExpr a)

-- For each def, by its position, the number of references to it from the
-- roots and from the defs that the roots reach.
countUses :: Int -> M.Map Id (NumDef a) -> [Id] -> UArray Int Int
countUses n defs roots = runSTUArray (do
    uses <- newArray (0, n - 1) 0
    let count [] = return ()
        count (i:is) =
            case M.lookup i defs of
              Nothing -> internalError ("countUses: " ++ ppReadable i)
              Just (NumDef k e) -> do
                  u <- readArray uses k
                  writeArray uses k (u + 1)
                  -- a def's own references count once, when it is reached
                  count (if u == 0 then iValVarsOnto e is else is)
    count roots
    return uses)

-- The definition references in e, one entry per occurrence: iInlineUseLimit
-- counts uses from the duplicates.  Built onto an accumulator, because
-- appending the subterms' lists copies each entry once per enclosing node.
iValVars :: IExpr a -> [Id]
iValVars e = iValVarsOnto e []

iValVarsOnto :: IExpr a -> [Id] -> [Id]
iValVarsOnto = go
  where go (IAps e _ es) acc = go e (foldr go acc es)
        go (ICon i (ICValue { })) acc = i : acc
        go (ICon i (ICUndet {imVal = Just e})) acc = go e acc
        go (ICon _ _) acc = acc
        go e _ = internalError ("iValVars: " ++ ppReadable e)

-- #############################################################################
-- #
-- #############################################################################

-- zshow   (IAps (ICon _ (ICPrim _ PrimFmtConcat)) _ [e0, e1]) = text "(FmtConcat "  <+> (zshow e0) <+> (zshow e1) <+> text ")"
-- zshow x@(IAps (ICon _ (ICPrim _ PrimIf)) _ [cond, e0, e1]) = text "(? " <> (zshow e0) <+> text " : " <+> (zshow e1) <+> text ")"
-- zshow   (IAps (ICon fid f@(ICForeign {fcallNo = n, iConType = ict})) ts es) = text (pfpString (unQualId fid)) <> text (show n) <> text "# (" <> sep (map zshow es) <> text ")"
-- zshow   (IAps _ _ [e]) | isAVFFWithFmts e = text("<ZZ ") <> (zshow e) <> text(">")
-- zshow   (IAps icJoinActions _ es@(a:b:rest))  = text("action { ") <> sep (map zshow es) <> text("} endaction")
-- zshow   (ICon _ ICString {iStr = xx}) = text ("\"" ++ xx ++ "\"")
-- zshow   x@(ICon i ICValue {}) = text ("<ref " ++ show i ++ " > ")
-- -- zshow x | (myGetType "K1") x == itFmt = text "<Fmt>"
-- -- zshow x | (myGetType "K1") x == itAction = text ("<Action> " ++ (show x))
-- -- zshow x | isitActionValue_ ((myGetType "K1") x) = text ("<ActionValue_> " ++ (show x))
-- zshow (IAps x ts es) = sep (map zshow es)
-- zshow x = text "<?>"
-- -- zshow x = text ("<?> " ++ ppReadable x)
-- -- zshow x = text (show x)
