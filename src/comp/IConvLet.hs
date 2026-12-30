-- Package of utility functions used by iConvLet in IConv
module IConvLet(
                docycles, reorderDs, unpoly, clauseBindings,
                mayHaveComplicatedLetrecCycle
            ) where

import qualified Data.List as List
import qualified Data.Set as S

import Util(mapSnd)
import PFPrint(pfpString)
import CFreeVars(getFVDl, getPVs, getVQuals)
import Error(internalError, ErrMsg(..), ErrorHandle, bsErrorUnsafe)
import Position
import CSyntax
import CSyntaxUtil(mkPairType)
import CFreeVars(getFVDl)
import SCC(scc)
import Id
import PreIds(idPrimFst, idPrimSnd, idPrimPair)

clauseBindings :: [CClause] -> S.Set Id
clauseBindings cs = S.unions [getPVs ps `S.union` getVQuals qs |
                              CClause ps qs _ <- cs]

-- Whether converting the package may report
-- EMutualRecursionComplicatedClause (see many_cycle): some letrec group
-- has a cycle through a binding that generalizes a type variable.  The
-- graph is the one iConvLet builds, and iConvPackage converts only the
-- CValueSign (CDefT) definitions.  -check-only, which does not convert
-- the package, converts it when this holds.
mayHaveComplicatedLetrecCycle :: CPackage -> Bool
mayHaveComplicatedLetrecCycle (CPackage _ _ _ _ _ ds _) =
    or [ lrc d | CValueSign d@(CDefT {}) <- ds ]

complicatedCycle :: [CDefl] -> Bool
complicatedCycle ds =
    let complicated = [ i | CLValueSign (CDefT i (_:_) _ _) _ <- ds ]
        is = S.fromList [ i | CLValueSign (CDefT i _ _ _) _ <- ds ]
        graph = [ (i, filter (/= i) (S.toList (snd (getFVDl d) `S.intersection` is)))
                | d@(CLValueSign (CDefT i _ _ _) _) <- ds ]
        cyclic = S.fromList (concat [ c | c@(_:_:_) <- scc graph ])
    in  not (null complicated) && any (`S.member` cyclic) complicated

-- Whether any letrec group in it has a complicated cycle
class LetrecCycles a where
    lrc :: a -> Bool

instance (LetrecCycles a) => LetrecCycles [a] where
    lrc = any lrc

instance (LetrecCycles a) => LetrecCycles (Maybe a) where
    lrc = maybe False lrc

instance LetrecCycles CDef where
    lrc (CDefT _ _ _ cs) = lrc cs
    lrc (CDef _ _ cs) = lrc cs

instance LetrecCycles CClause where
    lrc (CClause _ qs e) = lrc qs || lrc e

instance LetrecCycles CQual where
    lrc (CQGen _ _ e) = lrc e
    lrc (CQFilter e) = lrc e

instance LetrecCycles CDefl where
    lrc (CLValueSign d qs) = lrc d || lrc qs
    lrc (CLValue _ cs qs) = lrc cs || lrc qs
    lrc (CLMatch _ e) = lrc e

instance LetrecCycles CCaseArm where
    lrc (CCaseArm _ qs e) = lrc qs || lrc e

instance LetrecCycles CStmt where
    lrc (CSBindT _ me _ _ e) = lrc me || lrc e
    lrc (CSBind _ me _ e) = lrc me || lrc e
    lrc (CSletseq ds) = lrc ds
    lrc (CSletrec ds) = complicatedCycle ds || lrc ds
    lrc (CSExpr me e) = lrc me || lrc e

instance LetrecCycles CMStmt where
    lrc (CMStmt s) = lrc s
    lrc (CMrules e) = lrc e
    lrc (CMinterface e) = lrc e
    lrc (CMTupleInterface _ es) = lrc es

instance LetrecCycles CRule where
    lrc (CRule _ me qs e) = lrc me || lrc qs || lrc e
    lrc (CRuleNest _ me qs rs) = lrc me || lrc qs || lrc rs

instance LetrecCycles COp where
    lrc (CRand e) = lrc e
    lrc (CRator _ _) = False

instance LetrecCycles CExpr where
    lrc e =
      case e of
        Cletrec ds b -> complicatedCycle ds || lrc ds || lrc b
        Cletseq ds b -> lrc ds || lrc b
        CLam _ b -> lrc b
        CLamT _ _ b -> lrc b
        CSelect b _ -> lrc b
        CCon _ es -> lrc es
        Ccase _ b arms -> lrc b || lrc arms
        CStruct _ _ fs -> lrc (map snd fs)
        CStructUpd b fs -> lrc b || lrc (map snd fs)
        Cwrite _ a b -> lrc a || lrc b
        CApply f es -> lrc f || lrc es
        CTaskApply f es -> lrc f || lrc es
        CTaskApplyT f _ es -> lrc f || lrc es
        CBinOp a _ b -> lrc a || lrc b
        CHasType b _ -> lrc b
        Cif _ a b c -> lrc a || lrc b || lrc c
        CSub _ a b -> lrc a || lrc b
        CSub2 a b c -> lrc a || lrc b || lrc c
        CSubUpdate _ a (h, l) b -> lrc a || lrc h || lrc l || lrc b
        Cmodule _ ss -> lrc ss
        Cinterface _ _ ds -> lrc ds
        CmoduleVerilog m _ _ _ as _ _ _ -> lrc m || lrc (map snd as)
        Cdo _ ss -> lrc ss
        Caction _ ss -> lrc ss
        Crules _ rs -> lrc rs
        COper ops -> lrc ops
        CCon1 _ _ b -> lrc b
        CSelectTT _ b _ -> lrc b
        CConT _ _ es -> lrc es
        CStructT _ fs -> lrc (map snd fs)
        CmoduleVerilogT _ m _ _ _ as _ _ _ -> lrc m || lrc (map snd as)
        CTApply f _ -> lrc f
        -- the rest hold no expressions
        _ -> False

-- A tuple binding is in scope over the entire let, including its body.
-- Joining member names with '$' can produce a legal operator in that scope.
docycles :: ErrorHandle -> (Id -> Bool) -> [CDefl] -> [[Id]] -> [CDefl]
docycles errh inScope ds cycles =
    concat (snd (List.mapAccumL doGroup fresh cycles))
  where
    used = S.unions (map names ds)
    names d@(CLValueSign (CDefT i _ _ cs) qs) =
        S.insert i (S.unions [snd (getFVDl d), getVQuals qs, clauseBindings cs])
    names _ = internalError "docycles: untyped definition"
    fresh = [setInternal i | n <- [1..], let i = enumId "letrec" noPosition n,
                             not (inScope i), S.notMember i used]

    -- Reserve a tuple name and one possible wrapper per member.
    doGroup (tuple:ids) is@(_:_:_) =
        let (wrappers, rest) = splitAt (length is) ids
        in (rest, many_cycle errh tuple wrappers (reorderDs ds is))
    doGroup _ _ = internalError "docycles: invalid cycle"

type Pick_func = CExpr -> CExpr

-- examples of  "Pick_func" are fst, fst.snd, fst.snd.snd, ...


pick_func_list :: [CType] -> (CType,[Pick_func])
-- For a given size (defined by the length of the CType list),
-- this function returns a list of functions each of which "picks" the
-- Nth element out of a large tuple created out of primPairs.
-- For example, for size three, the list of functions returned
-- is [fst, fst.snd, snd.snd] where "." is the compose operator.

pick_func_list [] = internalError "pick_func_list : empty list"
pick_func_list [_] = internalError "pick_func_list : singleton"
pick_func_list [ft1,ft2] = (mkPairType ft1 ft2,
                            [(\x -> CApply (the_pick idPrimFst) [x]),
                             (\y -> CApply (the_pick idPrimSnd) [y])])
    where
          the_pick :: Id -> CExpr
          the_pick x = (CTApply (CSelectT idPrimPair x) [ft1, ft2])

pick_func_list (a:rest) = let (t_rest, p_rest) = pick_func_list rest
                              the_pick :: Id -> CExpr
                              the_pick x = CTApply (CSelectT idPrimPair x) [a,t_rest]
                              apply_the_pick :: Pick_func -> Pick_func
                              apply_the_pick f = let
                                  g x = f (CApply (the_pick idPrimSnd) [x])
                                        in g
                                           -- ((CApply (the_pick idPrimSnd)) . )
                              first x = CApply (the_pick idPrimFst) [x]
                          in
                             (mkPairType a t_rest,
                              first:
                              (map apply_the_pick  p_rest))

-- turns a list of expressions into a tuple expression
typed_pair_expr :: [(CExpr,CType)] -> CExpr
typed_pair_expr [] = internalError "typed_pair_expr : empty list"
typed_pair_expr [_] = internalError "typed_pair_expr : singleton"
typed_pair_expr [(e1, ft1), (e2, ft2)] = CStructT (mkPairType ft1 ft2)
                                          [(idPrimFst, e1), (idPrimSnd, e2)]
typed_pair_expr ((e,ty):rest) =
    let rest_e = typed_pair_expr rest
    in case rest_e of
         (CStructT rest_t _) -> CStructT (mkPairType ty rest_t)
                                [(idPrimFst, e), (idPrimSnd, rest_e)]
         _ -> internalError "typed_pair_expr . rest_e"

-- Tie one recursive tuple with primFix. Its inner projections give the
-- original expressions their recursive bindings, and the outer projections
-- bind the same names in the body of the let.
many_cycle :: ErrorHandle -> Id -> [Id] -> [CDefl] -> [CDefl]
many_cycle errh tuple wrappers ds@(d1:_)
    -- The projections use the tuple without type applications. Check every
    -- member, including point-free ones. Dictionaries are ordinary arguments.
    | i:_ <- [i | CLValueSign (CDefT i (_:_) _ _) _ <- ds] =
        bsErrorUnsafe errh
            [(getPosition i, EMutualRecursionComplicatedClause (pfpString i))]
    | otherwise = answer : pick_defs
    where def_id = setIdPosition (getPosition d1) tuple
          answer :: CDefl
          answer = CLValueSign def quals
          def :: CDef
          def = CDefT def_id [] def_qtype [CClause [] [] def_expr]
              where
                def_qtype = CQType [] (fst picks)
                def_expr = Cletrec pick_defs inner_expr
                inner_expr = typed_pair_expr (zip (zipWith get_expression wrappers ds)
                                                  types)
          quals :: [CQual]
          quals = concatMap get_quals ds

          get_type :: CDefl -> CType
          get_type (CLValueSign (CDefT _ _ (CQType _ t) _ ) _ ) = t
          get_type _ = internalError ("many_cycle . get_type")
          get_expression :: Id -> CDefl -> CExpr
          get_expression _ (CLValueSign (CDefT _ _ _ [CClause [] [] e]) _) = e
          get_expression name (CLValueSign (CDefT i _ qt clauses) _) =
              -- A sequential let keeps recursive calls in the scope of the
              -- projections while preserving patterns and guards intact.
              let tmp = setIdPosition (getPosition i) name
                  tmp_def = CLValueSign (CDefT tmp [] qt clauses) []
              in Cletseq [tmp_def] (CVar tmp)
          get_expression _ _ = internalError "many_cycle . get_expression"
          get_quals :: CDefl -> [CQual]
          get_quals (CLValueSign _ me) = me
          get_quals _ = internalError "many_cycle . get_quals"
          types :: [CType]
          types = map get_type ds

          picks :: (CType,[Pick_func])
          picks = pick_func_list types

          pick_defs :: [CDefl]
          pick_defs = zipWith create_def ds (snd picks)

          create_def :: CDefl -> Pick_func -> CDefl
          create_def (CLValueSign (CDefT i _ qt _) qs) pick =
              CLValueSign (CDefT i [] qt [CClause [] [] (pick (CVar def_id))]) qs
          create_def _ _ = internalError "many_cycle . create_def"

many_cycle _ _ _ [] = internalError "many_cycle on empty list"

-- Prevent polymorphic recursion in self-recursive bindings.
-- Not clear why.
unpoly :: Id -> CExpr -> CExpr
unpoly i (CLam _ _) = internalError "IConv.unpoly: CLam"
unpoly i (CLamT _ _ _) = internalError "IConv.unpoly: CLamT"
unpoly i (Cletrec ds e) = Cletrec (map (unpolyd i) ds) (unpoly i e)
unpoly i (Cletseq ds e) = Cletseq (map (unpolyd i) ds) (unpoly i e)
unpoly i (CSelect _ _) = internalError "IConv.unpoly: CSelect"
unpoly i (CCon _ _) = internalError "IConv.unpoly: CCon"
unpoly i (Ccase _ _ _) = internalError "IConv.unpoly: Ccase"
unpoly i (CStruct _ _ _) = internalError "IConv.unpoly: CStruct"
unpoly i (CStructUpd _ _) = internalError "IConv.unpoly: CStructUpd"
unpoly i (Cwrite _ _ _) = internalError "IConv.unpoly: Cwrite"
unpoly i e@(CAny {}) = e
unpoly i e@(CVar _) = e
-- this is the interesting case
unpoly i (CApply (CTApply f@(CVar i') _) es) | i == i' = CApply f (map (unpoly i) es)
unpoly i (CApply e es) = CApply (unpoly i e) (map (unpoly i) es)
unpoly i (CTaskApplyT e t es) = CTaskApplyT (unpoly i e) t (map (unpoly i) es)
unpoly i (CTaskApply _ _) = internalError "IConv.unpoly: CTaskApply"
unpoly i (CLit _) = internalError "IConv.unpoly: CLit"
unpoly i (CBinOp _ _ _) = internalError "IConv.unpoly: CBinOp"
unpoly i (CHasType _ _) = internalError "IConv.unpoly: CHasType"
unpoly i (Cif _ _ _ _) = internalError "IConv.unpoly: Cif"
unpoly i (CSub _ _ _) = internalError "IConv.unpoly: CSub"
unpoly i (CSub2 _ _ _) = internalError "IConv.unpoly: CSub2"
unpoly i (CSubUpdate _ _ _ _) = internalError "IConv.unpoly: CSubUpdate"
unpoly i (Cmodule _ _) = internalError "IConv.unpoly: Cmodule"
unpoly i (Cinterface pos ii ds) = Cinterface pos ii (map (unpolyd i) ds)
unpoly i (CmoduleVerilog _ _ _ _ _ _ _ _) = internalError "IConv.unpoly: CmoduleVerilog"
unpoly i (CForeignFuncC { }) = internalError "IConv.unpoly: CForeignFuncC"
unpoly i (Cdo _ _) = internalError "IConv.unpoly: Cdo"
unpoly i (Caction _ _) = internalError "IConv.unpoly: Caction"
unpoly i (Crules ps rs) = Crules ps (map (unpolyr i) rs)
unpoly i (COper _) = internalError "IConv.unpoly: COper"
unpoly i (CCon1 _ _ _) = internalError "IConv.unpoly: CCon1"
unpoly i (CSelectTT _ _ _) = internalError "IConv.unpoly: CSelectTT"
unpoly i (CCon0 _ _) = internalError "IConv.unpoly: CCon0"
unpoly i (CConT t ii es) = CConT t ii (map (unpoly i) es)
unpoly i (CStructT t ies) = CStructT t (mapSnd (unpoly i) ies)
unpoly i e@(CSelectT _ _) = e
unpoly i e@(CLitT _ _) = e
unpoly i e@(CAnyT {}) = e
unpoly i (CmoduleVerilogT t e ui clks rsts ses xs v p) = CmoduleVerilogT t (unpoly i e) ui clks rsts (mapSnd (unpoly i) ses) xs v p
unpoly i e@(CForeignFuncCT { }) = e
unpoly i (CTApply e ts) = CTApply (unpoly i e) ts
unpoly i e@(Cattributes ppos) = e
-- Currently exhaustive - uncomment to kill warning
-- unpoly i e = internalError ("IConv.unpoly: fell off! :"++(show e))

unpolyd :: Id -> CDefl -> CDefl
unpolyd i (CLValueSign d qs) = CLValueSign (unpolydd i d) (map (unpolyq i) qs)
unpolyd i (CLValue _ _ _) = internalError "IConv.unpolyd: CLValue"
unpolyd i (CLMatch _ _) = internalError "IConv.unpolyd: CLValue"

unpolyr :: Id -> CRule -> CRule
unpolyr i (CRule ps me qs e) = CRule ps (fmap (unpoly i) me) (map (unpolyq i) qs) (unpoly i e)
unpolyr i (CRuleNest ps me qs rs) = CRuleNest ps (fmap (unpoly i) me) (map (unpolyq i) qs) (map (unpolyr i) rs)

unpolydd :: Id -> CDef -> CDef
unpolydd i (CDef _ _ _) = internalError "IConv.unpolydd: CDef"
unpolydd i (CDefT ii vs t cs) = CDefT ii vs t (map (unpolyc i) cs)

unpolyq :: Id -> CQual -> CQual
unpolyq i (CQGen t p e) = CQGen t p (unpoly i e)
unpolyq i (CQFilter e) = CQFilter (unpoly i e)

unpolyc :: Id -> CClause -> CClause
unpolyc i (CClause ps qs e) = CClause ps (map (unpolyq i) qs) (unpoly i e)

reorderDs :: [CDefl] -> [Id] -> [CDefl]
reorderDs ds is = map get is
--        trace ("order: " ++ (ppReadable is) ++ "\n") $
--        trace ("definitions: " ++ (ppReadable ds) ++ "\n") $
--        trace ("result: " ++ (ppReadable result) ++ "\n") $ result
  where get i = head [ d | d@(CLValueSign (CDefT i' _ _ _) _) <- ds, i == i' ]
--        result = map get is
