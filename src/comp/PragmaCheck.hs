module PragmaCheck ( checkModuleArgPragmas,
                     checkModulePortNames,
                     ArgInfo(..),
                     extractVTPairs,
                     renamePProps,
                     applyDefaultArgAttrs
                   ) where

import qualified Data.Map as M

import Control.Monad(msum)
import Data.List(groupBy, sort, partition, nub, intersect)
import Data.Maybe(listToMaybe, mapMaybe, catMaybes, fromMaybe, isJust, isNothing)

import Util(thd, fst3, headOrErr)

import Verilog(vKeywords, vIsValidIdent)

import Error(EMsg, ErrMsg(..))
import ErrorMonad(ErrorMonad(..))
import Position
import Id
import PreIds(idDefaultClock, idDefaultReset, idCLK, idCLK_GATE, mk_no)

import FStringCompat
import PreStrings(fsUnderscore)
import Flags(Flags(..))

import Pragma
import CType
import Type(tClock, tReset)


-- ==============================

data ArgInfo = Simple Id CType
             -- Bool tracks Vector vs. ListN
             | Vector Bool Id CType [ArgInfo]

extractVTPairs :: ArgInfo -> [(Id, CType)]
extractVTPairs (Vector _ _ _ ais) = concatMap extractVTPairs ais
extractVTPairs (Simple v t) = [(v,t)]


-- adjust PProps to account for Vector arguments
renamePProps :: [(Id, CType, ArgInfo)] -> [PProp] -> [PProp]
renamePProps vtis pps =
    let renameMap = M.fromList
                       [ (i_orig, new_is)
                             | (i_orig, _, ai@(Vector {})) <- vtis,
                               let new_is = map fst (extractVTPairs ai) ]
        fixPProp (PPclock_osc is) =
            (PPclock_osc (concatMap fixRenameProp is))
        fixPProp (PPclock_gate is) =
            (PPclock_gate (concatMap fixRenameProp is))
        fixPProp (PPreset_port is) =
            (PPreset_port (concatMap fixRenameProp is))
        fixPProp (PParg_param is) =
            (PParg_param (concatMap fixRenameProp is))
        fixPProp (PParg_port is) =
            (PParg_port (concatMap fixRenameProp is))
        fixPProp (PParg_clocked_by is) =
            (PParg_clocked_by (concatMap fixClkRstProp is))
        fixPProp (PParg_reset_by is) =
            (PParg_reset_by (concatMap fixClkRstProp is))
        fixPProp (PPgate_inhigh is) =
            (PPgate_inhigh (concatMap fixSetProp is))
        fixPProp (PPgate_unused is) =
            (PPgate_unused (concatMap fixSetProp is))
        fixPProp (PPparam is) =
            (PPparam (concatMap fixSetProp is))
        fixPProp (PPgate_input_clocks is) =
            (PPgate_input_clocks (concatMap fixSetProp is))
        fixPProp p = p

        fixSetProp :: Id -> [Id]
        fixSetProp i1 = fromMaybe [i1] (M.lookup i1 renameMap)

        fixClkRstProp :: (Id, String) -> [(Id, String)]
        fixClkRstProp (i1,s) =
            case (M.lookup i1 renameMap) of
              Just new_is -> [ (new_i,s) | new_i <- new_is ]
              Nothing -> [(i1,s)]

        fixRenameProp :: (Id, String) -> [(Id, String)]
        fixRenameProp (i1,s) =
            let istr = getIdBaseString i1
                rename i2 str = let i2str = getIdBaseString i2
                                    suf = drop (length istr) i2str
                                in  str ++ suf
            in  case (M.lookup i1 renameMap) of
                  Just new_is -> [ (new_i,rename new_i s) | new_i <- new_is ]
                  Nothing -> [(i1,s)]
    in
        map fixPProp pps


-- ==============================
-- Apply attributes for the default clock/reset to designated arguments

-- When an argument is designated as the module's default clock or reset
-- (with the "default_clock"/"default_reset" attributes), the attributes
-- which refer to the default clock or reset by name -- naming its ports
-- (default_clock_osc, default_clock_gate, default_reset_port), gating it
-- (default_gate_inhigh, default_gate_unused, gate_input_clocks) or
-- relating it to other clocks (clock_family, clock_ancestors) -- apply
-- to the designated argument: the argument's name is used inside the
-- module and the specified names are used for the ports on the boundary.
-- The same holds for the clocked_by and reset_by attributes of other
-- arguments, which can name the default clock or reset as their value.
-- This function rewrites such references to refer to the designated
-- argument directly, so that the existing handling of argument
-- attributes applies downstream.
-- (References with an empty port name are not renames -- an empty name
-- for the default clock/reset is how no_default_clock/no_default_reset
-- are represented -- so those are left alone.)
applyDefaultArgAttrs :: [PProp] -> [PProp]
applyDefaultArgAttrs pps =
    let m_clk_arg = getDefaultClockArg pps
        m_rst_arg = getDefaultResetArg pps

        substId def_id (Just arg) i | (i == def_id) = arg
        substId _ _ i = i
        substClk = substId idDefaultClock m_clk_arg
        substRst = substId idDefaultReset m_rst_arg

        substPair subst p@(_, "") = p
        substPair subst (i, s) = (subst i, s)

        -- the value of clocked_by/reset_by is the name of a clock/reset
        substName def_id (Just arg) (i, s)
            | (s == getIdBaseString def_id) = (i, getIdBaseString arg)
        substName _ _ p = p
        substClkName = substName idDefaultClock m_clk_arg
        substRstName = substName idDefaultReset m_rst_arg

        fixPProp (PPclock_osc ps)   = PPclock_osc (map (substPair substClk) ps)
        fixPProp (PPclock_gate ps)  = PPclock_gate (map (substPair substClk) ps)
        fixPProp (PPgate_inhigh is) = PPgate_inhigh (map substClk is)
        fixPProp (PPgate_unused is) = PPgate_unused (map substClk is)
        fixPProp (PPgate_input_clocks is) =
            PPgate_input_clocks (map substClk is)
        fixPProp (PPclock_family is)     = PPclock_family (map substClk is)
        fixPProp (PPclock_ancestors iss) =
            PPclock_ancestors (map (map substClk) iss)
        fixPProp (PPreset_port ps)  = PPreset_port (map (substPair substRst) ps)
        fixPProp (PParg_clocked_by ps) = PParg_clocked_by (map substClkName ps)
        fixPProp (PParg_reset_by ps)   = PParg_reset_by (map substRstName ps)
        fixPProp p = p
    in  if (isNothing m_clk_arg) && (isNothing m_rst_arg)
        then pps
        else map fixPProp pps


-- ==============================
-- Initial sanity check of module pragmas relating to module arguments

modifies :: Id -> PProp -> Bool
modifies n (PPclock_osc ps)   = n `elem` (map fst ps)
modifies n (PPclock_gate ps)  = n `elem` (map fst ps)
modifies n (PPreset_port ps)  = n `elem` (map fst ps)
modifies n (PParg_param ps)   = n `elem` (map fst ps)
modifies n (PParg_port ps)    = n `elem` (map fst ps)
modifies n (PParg_clocked_by ps)
                              = n `elem` (map fst ps)
modifies n (PParg_reset_by ps)
                              = n `elem` (map fst ps)
modifies n (PPgate_inhigh is) = n `elem` is
modifies n (PPgate_unused is) = n `elem` is
modifies n (PPparam is)       = n `elem` is
modifies n (PPdefault_clock_arg i) = n == i
modifies n (PPdefault_reset_arg i) = n == i
modifies _ _                  = False

isParam :: PProp -> Bool
isParam (PPparam _)     = True
isParam (PParg_param _) = True
isParam _               = False

isOscOrGate :: PProp -> Bool
isOscOrGate (PPclock_osc _)   = True
isOscOrGate (PPclock_gate _)  = True
isOscOrGate (PPgate_inhigh _) = True
isOscOrGate (PPgate_unused _) = True
isOscOrGate (PPdefault_clock_arg _) = True
isOscOrGate _                 = False

isReset :: PProp -> Bool
isReset (PPreset_port _)     = True
isReset (PParg_clocked_by _) = True
isReset (PPdefault_reset_arg _) = True
isReset _                    = False

isArg :: PProp -> Bool
isArg (PParg_port _)       = True
isArg (PParg_clocked_by _) = True
isArg (PParg_reset_by _)   = True
isArg _                    = False

checkArgType :: (PProp -> Bool) -> String -> (Id, [PProp]) -> Maybe EMsg
checkArgType ok reason (arg, ps) =
  let bad = filter (not . ok) ps
  in  case bad of
        []     -> Nothing
        (pp:_) -> Just (getPosition arg,
                        EAttributeOnWrongArgType (getModulePragmaName pp)
                                                 (getIdBaseString arg)
                                                 reason)

checkArgName :: [String] -> Position -> PProp -> Maybe EMsg
checkArgName arg_names pos pp =
  let ns = getPragmaArgNames (sanitize pp)
  in listToMaybe [ (pos, EAttributeNoSuchArg (getModulePragmaName pp) n)
                 | n <- ns
                 , n `notElem` arg_names ]
  where ignored  = [ idDefaultClock, idDefaultReset ]
        ignored2 = zip ignored (repeat "")
        fixed xs ign = [ x | x <- xs, x `notElem` ign ]
        sanitize (PPclock_osc ps)   = PPclock_osc   (fixed ps ignored2)
        sanitize (PPreset_port ps)  = PPreset_port  (fixed ps ignored2)
        sanitize (PPgate_inhigh is) = PPgate_inhigh (fixed is ignored)
        sanitize (PPgate_unused is) = PPgate_unused (fixed is ignored)
        sanitize pp                 = pp

checkArgClockedBy :: [String] -> (Id, [PProp]) -> Maybe EMsg
checkArgClockedBy clk_names (arg, ps) =
    let mclk = listToMaybe $ catMaybes $
                 [ lookup arg xs | PParg_clocked_by xs <- ps ]
    in  case mclk of
          Just str | (str `notElem` clk_names)
            -> let arg_pos = getPosition arg
               in  Just (arg_pos, EClockedByBadName str clk_names)
          _ -> Nothing

checkArgResetBy :: [String] -> (Id, [PProp]) -> Maybe EMsg
checkArgResetBy rst_names (arg, ps) =
    let mrst = listToMaybe $ catMaybes $
                 [ lookup arg xs | PParg_reset_by xs <- ps ]
    in  case mrst of
          Just str | (str `notElem` rst_names)
            -> let arg_pos = getPosition arg
               in  Just (arg_pos, EResetByBadName str rst_names)
          _ -> Nothing


-- This is the entry point for sanity checking module argument pragmas
-- (even when not synthesizing the module, these checks can be made)
checkModuleArgPragmas :: Position -> [PProp] -> [PProp] ->
                         [(Id, CType, ArgInfo)] ->
                         ErrorMonad ()
checkModuleArgPragmas pos pps_orig pps vtis =
    let

    -- ---------------
    -- compute pragma info for each port

        -- ----------
        -- implicit clock and reset arguments

        default_clk_arg =
            if (hasDefaultClk pps)
            then let id = setIdPosition pos idDefaultClock
                     ty = tClock
                 in  [(id, ty, Simple id ty)]
            else []
        default_rst_arg =
            if (hasDefaultRst pps)
            then let id = setIdPosition pos idDefaultReset
                     ty = tReset
                 in  [(id, ty, Simple id ty)]
            else []

        -- ----------
        -- Functions to identify the type of arguments

        isVector (Vector {}) = True
        isVector (Simple {}) = False

        isCoreTypeOf t (Simple i it) = (it == t)
        isCoreTypeOf t (Vector _ _ it []) = (it == t)
        isCoreTypeOf t (Vector _ _ it is) =
            (it == t) || isCoreTypeOf t (headOrErr "isCoreTypeOf" is)

        -- we could check "t", but "i" also contains the type
        isClk (_,t,i) = isCoreTypeOf tClock i
        isRst (_,t,i) = isCoreTypeOf tReset i

        -- save effort by looking in the pre-expanded PProps
        isParamArg (i,_,_) = isParamModArg pps_orig i

        -- ----------
        -- Separate the arguments by type

        (cs,others)   = partition isClk vtis
        (rs,others')  = partition isRst others
        (params,ports) = partition isParamArg others'
        clks  = default_clk_arg ++ cs
        rsts  = default_rst_arg ++ rs

        -- expand the arg names (for Vector) and pair the arg names
        -- with the PProp which modify them (using the PProps which
        -- have themselves been expanded)
        clk_info =
            [ (i, ps) | (i, _, Simple {}) <- clks,
                        let ps = filter (modifies i) pps ] ++
            [ (i, ps) | (_, _, Vector _ _ _ ais) <- clks,
                        (i,_) <- concatMap extractVTPairs ais,
                        let ps = filter (modifies i) pps ]
        rst_info =
            [ (i, ps) | (i, _, Simple {}) <- rsts,
                        let ps = filter (modifies i) pps ] ++
            [ (i, ps) | (_, _, Vector _ _ _ ais) <- rsts,
                        (i,_) <- concatMap extractVTPairs ais,
                        let ps = filter (modifies i) pps ]
        port_info =
            [ (i, ps) | (i, _, Simple {}) <- ports,
                        let ps = filter (modifies i) pps ] ++
            [ (i, ps) | (_, _, Vector _ _ _ ais) <- ports,
                        (i,_) <- concatMap extractVTPairs ais,
                        let ps = filter (modifies i) pps ]
        param_info =
            [ (i, ps) | (i, _, Simple {}) <- params,
                        let ps = filter (modifies i) pps ] ++
            [ (i, ps) | (_, _, Vector _ _ _ ais) <- params,
                        (i,_) <- concatMap extractVTPairs ais,
                        let ps = filter (modifies i) pps ]

        all_info = clk_info ++ rst_info ++ port_info ++ param_info

    -- ---------------
    -- it is an error if there is an empty clock/reset prefix and no name
    -- given for a default clock/reset

        emsg0 =
            let clk_prefixes = [s | PPCLK s <- pps ]
                clk_prefix = listToMaybe clk_prefixes
                ps = filter (modifies idDefaultClock) pps
                default_clock_osc =
                    listToMaybe $ catMaybes $
                      [ lookup idDefaultClock xs | PPclock_osc xs <- ps ]
                -- the names given for the default clock's port (as written,
                -- before they are applied to a designated argument)
                osc_names = [ s | PPclock_osc xs <- pps_orig, (i, s) <- xs,
                                  i == idDefaultClock, not (null s) ]
            in  case (clk_prefixes, clk_prefix, default_clock_osc) of
                    (s:_: _, _, _) ->
                        Just (pos, EMultipleAttribute $ getModulePragmaName $ PPCLK s)
                    -- only one name can be given (it can be repeated)
                    _ | (s:ss) <- osc_names, any (/= s) ss ->
                        Just (pos, EMultipleAttribute "default_clock_osc")
                    -- an empty prefix is OK if there is no default clock port
                    -- (because an argument is designated as the default clock)
                    (_, Just "", Nothing)
                        | isNothing (getDefaultClockArg pps) ->
                        Just (pos, EEmptyPrefixNoPortName
                                       (getIdBaseString idDefaultClock))
                    _ -> Nothing

        emsg1 =
            let gate_prefixes = [ s | PPGATE s <- pps ]
                gate_prefix = listToMaybe gate_prefixes
                ps = filter (modifies idDefaultClock) pps
                default_clock_gate =
                    listToMaybe $ catMaybes $
                      [ lookup idDefaultClock xs | PPclock_gate xs <- ps ]
                -- the names given for the default clock's gate port (as
                -- written, before they are applied to a designated argument)
                gate_names = [ s | PPclock_gate xs <- pps_orig, (i, s) <- xs,
                                   i == idDefaultClock, not (null s) ]
            in  case (gate_prefixes, gate_prefix, default_clock_gate) of
                    (s:_:_, _, _) ->
                        Just (pos, EMultipleAttribute $ getModulePragmaName $ PPGATE s)
                    -- only one name can be given (it can be repeated)
                    _ | (s:ss) <- gate_names, any (/= s) ss ->
                        Just (pos, EMultipleAttribute "default_clock_gate")
                    (_, Just "", Nothing)
                        | isNothing (getDefaultClockArg pps) ->
                        Just (pos, EEmptyPrefixNoPortName
                                       (getIdBaseString idDefaultClock))
                    _ -> Nothing

        emsg2 =
            let rst_prefixes = [ s | PPRSTN s <- pps ]
                rst_prefix = listToMaybe rst_prefixes
                ps = filter (modifies idDefaultReset) pps
                default_reset_port =
                    listToMaybe $ catMaybes $
                      [ lookup idDefaultReset xs | PPreset_port xs <- ps ]
            in  case (rst_prefixes, rst_prefix, default_reset_port) of
                    (s:_:_, _, _) -> Just (pos, EMultipleAttribute $ getModulePragmaName $ PPRSTN s)
                    (_, Just "", Nothing)
                        | isNothing (getDefaultResetArg pps) ->
                        Just (pos, EEmptyPrefixNoPortName
                                       (getIdBaseString idDefaultReset))
                    _ -> Nothing

    -- ---------------
    -- it is an error if a clock is listed as both gated and ungated

        gated_clks = concat [ is | PPgate_input_clocks is <- pps ]
        ungated_clks = nub $ concat ([ is | PPgate_inhigh is <- pps ] ++
                                     [ is | PPgate_unused is <- pps ])
        conflicted_clks = gated_clks `intersect` ungated_clks
        emsg3 = case conflicted_clks of
                  (i:_) -> Just (getPosition i,
                                 EConflictingGateAttr (getIdBaseString i))
                  []    -> Nothing

    -- ---------------
    -- it is an error to apply an attribute to a param or to an
    -- argument of the wrong type

        emsg4 = msum $ concat $
                [ map (checkArgType isOscOrGate "a Clock")     clk_info
                , map (checkArgType isReset "a Reset")         rst_info
                , map (checkArgType isArg   "a port argument") port_info
                , map (checkArgType isParam "a parameter, not a module port")
                      param_info
                ]

    -- ---------------
    -- it is an error to apply an attribute to a non-existent argument

        all_args = [ getIdBaseString i | (i,_) <- all_info ]
        emsg5    = msum $ map (checkArgName all_args pos) pps

    -- ---------------
    -- it is an error if the associated clock is not one of the input clks

        -- XXX don't allow reference to vector clocks yet
        clks_nonvec = filter (not . isVector . thd) clks
        -- a designated default clock can be named as "default_clock" or
        -- by its own name (even when it is an element of a Vector)
        designated_clk_names =
            case (getDefaultClockArg pps) of
              Just i  -> [getIdBaseString idDefaultClock, getIdBaseString i]
              Nothing -> []
        clk_names = ["no_clock"] ++ designated_clk_names ++
                    [ n | n <- map (getIdBaseString . fst3) clks_nonvec,
                          n `notElem` designated_clk_names ]
        emsg6     = msum $ map (checkArgClockedBy clk_names)
                               -- only need to check resets and ports
                               (rst_info ++ port_info)

    -- ---------------
    -- it is an error if the associated reset is not one of the input rsts

        -- XXX don't allow reference to vector resets yet
        rsts_nonvec = filter (not . isVector . thd) rsts
        -- likewise for a designated default reset
        designated_rst_names =
            case (getDefaultResetArg pps) of
              Just i  -> [getIdBaseString idDefaultReset, getIdBaseString i]
              Nothing -> []
        rst_names = ["no_reset"] ++ designated_rst_names ++
                    [ n | n <- map (getIdBaseString . fst3) rsts_nonvec,
                          n `notElem` designated_rst_names ]
        emsg7    = msum $ map (checkArgResetBy rst_names)
                               -- only need to check ports
                               port_info

    -- ---------------
    -- it is an error to designate more than one argument as the default
    -- clock or reset

        emsg8 =
            let def_clk_args = [ i | PPdefault_clock_arg i <- pps ]
                def_rst_args = [ i | PPdefault_reset_arg i <- pps ]
                -- (as written, before they are applied to a designated
                -- argument)
                def_rst_renames = [ i | PPreset_port ps <- pps_orig,
                                        (i, s) <- ps,
                                        i == idDefaultReset, s /= "" ]
            in  case (def_clk_args, def_rst_args, def_rst_renames) of
                  (_:_:_, _, _) -> Just (pos, EMultipleAttribute "default_clock")
                  (_, _:_:_, _) -> Just (pos, EMultipleAttribute "default_reset")
                  (_, _, _:_:_) -> Just (pos, EMultipleAttribute "default_reset_port")
                  _ -> Nothing

    -- ---------------
    -- it is an error if the value of a "default_clock" or "default_reset"
    -- attribute names a whole Vector argument (an element can be
    -- designated, but not the vector)

        emsg10 =
            let vec_args = [ getIdBaseString v
                           | (v, _, Vector {}) <- vtis ]
                bad_clk = [ i | PPdefault_clock_arg i <- pps,
                                getIdBaseString i `elem` vec_args ]
                bad_rst = [ i | PPdefault_reset_arg i <- pps,
                                getIdBaseString i `elem` vec_args ]
            in  case (bad_clk, bad_rst) of
                  ((i:_), _) ->
                      Just (getPosition i,
                            EAttributeOnWrongArgType "default_clock"
                                (getIdBaseString i) "a Vector")
                  (_, (i:_)) ->
                      Just (getPosition i,
                            EAttributeOnWrongArgType "default_reset"
                                (getIdBaseString i) "a Vector")
                  _ -> Nothing

    -- ---------------
    -- it is an error if the value of a "default_reset" attribute does not
    -- name an argument; this is reported with a dedicated message (rather
    -- than by the generic check of emsg5), because in earlier releases
    -- this attribute provided a port name for the implicit default reset,
    -- and users migrating such code should be pointed at the
    -- "default_reset_port" attribute

        emsg11 =
            let all_args = [ getIdBaseString v | (v, _, _) <- vtis ] ++
                           [ getIdBaseString v'
                           | (_, _, ai@(Vector {})) <- vtis,
                             (v', _) <- extractVTPairs ai ]
                bad = [ i | PPdefault_reset_arg i <- pps,
                            getIdBaseString i `notElem` all_args ]
            in  case bad of
                  (i:_) -> Just (getPosition i,
                                 EDefaultResetNoSuchArg (getIdBaseString i))
                  [] -> Nothing

    -- ---------------
    -- it is an error if the value of a "default_clock" or "default_reset"
    -- attribute names an argument of the wrong type, or if the value of
    -- a "default_clock" attribute does not name an argument; this applies
    -- the checks of emsg4/emsg5 to just the designating attributes, since
    -- those checks report the first attribute which refers to the
    -- argument and that can be an attribute for the default (such as
    -- default_clock_osc) which has been applied to the argument

        emsg12 =
            let isDesignation (PPdefault_clock_arg _) = True
                isDesignation (PPdefault_reset_arg _) = True
                isDesignation _                       = False
                designations (arg, ps) = (arg, filter isDesignation ps)
                chkType ok reason = checkArgType ok reason . designations
            in  msum $ concat $
                [ map (chkType isOscOrGate "a Clock")     clk_info
                , map (chkType isReset "a Reset")         rst_info
                , map (chkType isArg   "a port argument") port_info
                , map (chkType isParam "a parameter, not a module port")
                      param_info
                , map (checkArgName all_args pos) (filter isDesignation pps)
                ]

    -- ---------------
    -- it is an error to name a port of a designated argument both with
    -- the attribute for the default (default_clock_osc, default_clock_gate
    -- or default_reset_port) and with an attribute on the argument itself
    -- (osc, gate or reset), since neither name should silently win

        emsg13 =
            let chk Nothing _ _ _ _ _ = Nothing
                chk (Just arg) def_id sel attr def_attr kind =
                    let -- names from the attribute for the default
                        dflt_names = [ s | pp <- pps_orig, (i, s) <- sel pp,
                                           i == def_id, not (null s) ]
                        -- all the names which now apply to the argument
                        arg_names = [ s | pp <- pps, (i, s) <- sel pp,
                                          i == arg ]
                        reason = "the designated default " ++ kind ++
                                 ", whose port is already named by the " ++
                                 def_attr ++ " attribute"
                    in  if (not (null dflt_names)) &&
                           (length arg_names > length dflt_names)
                        then Just (getPosition arg,
                                   EAttributeOnWrongArgType
                                       attr (getIdBaseString arg) reason)
                        else Nothing
                oscs (PPclock_osc ps)   = ps
                oscs _                  = []
                gates (PPclock_gate ps) = ps
                gates _                 = []
                ports (PPreset_port ps) = ps
                ports _                 = []
                m_clk = getDefaultClockArg pps
                m_rst = getDefaultResetArg pps
            in  msum [ chk m_clk idDefaultClock oscs "osc"
                           "default_clock_osc" "clock"
                     , chk m_clk idDefaultClock gates "gate"
                           "default_clock_gate" "clock"
                     , chk m_rst idDefaultReset ports "reset"
                           "default_reset_port" "reset"
                     ]

    -- An empty port name removes the default. Check the original names
    -- before a designation redirects them to a module argument.
        default_conflict =
            let oscs = [ s | PPclock_osc ps <- pps_orig, (i,s) <- ps,
                             i == idDefaultClock ]
                resets = [ s | PPreset_port ps <- pps_orig, (i,s) <- ps,
                               i == idDefaultReset ]
                conflicts names absent attrs =
                    [ (pos, EConflictingDefaultAttrs absent attr)
                    | any null names, (attr, True) <- attrs ]
                clock_attrs =
                    [ ("default_clock", isJust (getDefaultClockArg pps_orig))
                    , ("default_clock_osc", any (not . null) oscs)
                    , ("default_clock_gate", any ((== idDefaultClock) . fst)
                                              [ p | PPclock_gate ps <- pps_orig, p <- ps ])
                    , ("default_gate_inhigh", any (== idDefaultClock)
                                              [ i | PPgate_inhigh is <- pps_orig, i <- is ])
                    , ("default_gate_unused", any (== idDefaultClock)
                                              [ i | PPgate_unused is <- pps_orig, i <- is ]) ]
                reset_attrs =
                    [ ("default_reset", isJust (getDefaultResetArg pps_orig))
                    , ("default_reset_port", any (not . null) resets) ]
            in  listToMaybe (conflicts oscs "no_default_clock" clock_attrs ++
                             conflicts resets "no_default_reset" reset_attrs)

    -- ---------------
    -- report any errors or warnings

    -- (emsg8 and emsg10 through emsg13 are checked before emsg4/emsg5 so
    -- that problems with a designation are reported as such, not as
    -- generic problems with whichever attribute refers to the argument)
    in  case (msum [ default_conflict
                   , emsg0, emsg1, emsg2, emsg3, emsg8, emsg10, emsg11
                   , emsg12, emsg13, emsg4, emsg5, emsg6, emsg7 ]) of
          (Just e) -> EMError [e]
          Nothing  -> EMResult ()


-- ==============================
-- Check port names (for clash, keyword clash, non-verilog Id)

data ArgPortInfo =
    API { api_arg        :: Id           -- arg name
        , api_type       :: CType        -- arg type
        -- whether the arg is a Vector element
        -- and the original name of the argument
        , api_vector     :: Maybe Id
        , api_prefix     :: Maybe String -- user-given prefix
        , api_given_name :: Maybe String -- user-given name
        , api_port       :: Maybe Id     -- port Id, if exists
        }
  deriving (Show)

-- get the name as the user knows it; for Vectors, this is different
-- than "pi_arg"
getAPIArgName :: ArgPortInfo -> Id
getAPIArgName (API { api_vector = Just i }) = i
getAPIArgName (API { api_arg = i }) = i


mkPortName :: Id -> Maybe String -> Maybe String -> Id -> Id
mkPortName _ _ (Just n) i = setIdBaseString i n
mkPortName _ (Just pfx) Nothing i
  | pfx == ""    = i
  | i == emptyId = setIdBaseString i pfx
  | otherwise    = mkIdPre (concatFString [(mkFString pfx), fsUnderscore]) i
mkPortName def_pfx Nothing Nothing i
  | def_pfx == emptyId = i
  | i == emptyId       = setIdBase i (getIdBase def_pfx)
  | otherwise = mkIdPre (concatFString [(getIdBase def_pfx), fsUnderscore]) i


-- This is the entry point for checking module port names (both arguments
-- and interface ports).  This is
checkModulePortNames :: Flags -> Position -> [PProp] ->
                        -- argument info
                        [(Id, CType, ArgInfo)] ->
                        -- interface info
                        [(Id, CType, [IfcPragma])] ->
                        -- return the mapping from argument port to type
                        ErrorMonad [(Id, CType)]
checkModulePortNames flgs pos pps vtis ftps =
    let
        idrstn = (mk_no . mkFString . resetName) flgs

    -- ---------------
    -- Get the prefixes

        osc_prefix  = listToMaybe [ s | PPCLK s <- pps ]
        gate_prefix = listToMaybe [ s | PPGATE s <- pps ]
        rst_prefix  = listToMaybe [ s | PPRSTN s <- pps ]

    -- ---------------
    -- compute naming info for each module argument

        -- ----------
        -- implicit clock and reset arguments

        default_clk_arg =
            if (hasDefaultClk pps)
            then let id = setIdPosition pos idDefaultClock
                     ty = tClock
                 in  [(id, ty, Simple id ty)]
            else []
        default_rst_arg =
            if (hasDefaultRst pps)
            then let id = setIdPosition pos idDefaultReset
                     ty = tReset
                 in  [(id, ty, Simple id ty)]
            else []

        -- ----------
        -- Functions to identify the type of arguments

        isCoreTypeOf t (Simple i it) = (it == t)
        isCoreTypeOf t (Vector _ _ it []) = (it == t)
        isCoreTypeOf t (Vector _ _ it is) =
            (it == t) || isCoreTypeOf t (headOrErr "isCoreTypeOf" is)

        -- we could check "t", but "i" also contains the type
        isClk (_,t,i) = isCoreTypeOf tClock i
        isRst (_,t,i) = isCoreTypeOf tReset i

        -- ----------
        -- Separate the arguments by type

        (cs,others)   = partition isClk vtis
        (rs,others')  = partition isRst others
        (params,ports) = partition (\(i,_,_) -> isParamModArg pps i) others'
        clks  = default_clk_arg ++ cs
        gates = filter (\(i,_,_) -> isGatedInputClk pps i) clks
        rsts  = default_rst_arg ++ rs

        clk_arg_oscs =
            let mkOscPort (i,t,mv) =
                    let ps = filter (modifies i) pps
                        name = listToMaybe $ catMaybes $
                                 [ lookup i xs | PPclock_osc xs <- ps ]
                        -- default clock base name is ""
                        i' = if (i == idDefaultClock)
                             then setIdBaseString i ""
                             else i
                        port = Just (mkPortName idCLK osc_prefix name i')
                    in  (API i t mv osc_prefix name port)
            in  [ mkOscPort (i,t,Nothing)
                  | (i,t,Simple {}) <- clks ] ++
                [ mkOscPort (i,t,Just i_orig)
                  | (i_orig,_,Vector _ _ _ ais) <- clks,
                    (i,t) <- concatMap extractVTPairs ais ]

        clk_arg_gates =
            let mkGatePort (i,t,mv) =
                    let ps = filter (modifies i) pps
                        n0 = catMaybes $
                               [ lookup i xs | PPclock_gate xs <- ps ]
                        n1 = [ "" | PPgate_inhigh is <- ps, i `elem` is ]
                        n2 = [ "" | PPgate_unused is <- ps, i `elem` is ]
                        name = listToMaybe (n2 ++ n1 ++ n0)
                        -- default clock base name is ""
                        i' = if (i == idDefaultClock)
                             then setIdBaseString i ""
                             else i
                        port = if (null n1 && null n2)
                               then Just (mkPortName idCLK_GATE gate_prefix name i')
                               else Nothing
                    in  (API i t mv gate_prefix name port)
            in  [ mkGatePort (i,t,Nothing)
                  | (i,t,Simple {}) <- gates ] ++
                [ mkGatePort (i,t,Just i_orig)
                  | (i_orig,_,Vector _ _ _ ais) <- gates,
                    (i,t) <- concatMap extractVTPairs ais ]

        rst_arg_ports =
            let mkRstPort (i,t,mv) =
                    let ps = filter (modifies i) pps
                        name = listToMaybe $ catMaybes $
                                 [ lookup i xs | PPreset_port xs <- ps ]
                        -- default reset base name is ""
                        i' = if (i == idDefaultReset)
                             then setIdBaseString i ""
                             else i
                        port = Just (mkPortName idrstn rst_prefix name i')
                    in  (API i t mv rst_prefix name port)
            in  [ mkRstPort (i,t,Nothing)
                  | (i,t,Simple {}) <- rsts ] ++
                [ mkRstPort (i,t,Just i_orig)
                  | (i_orig,_,Vector _ _ _ ais) <- rsts,
                    (i,t) <- concatMap extractVTPairs ais ]

        port_arg_ports =
            let mkPort (i,t,mv) =
                    let ps = filter (modifies i) pps
                        name = listToMaybe $ catMaybes $
                                 [ lookup i xs | PParg_port xs <- ps ]
                        port = Just (mkPortName emptyId Nothing name i)
                    in  (API i t mv Nothing name port)
            in  [ mkPort (i,t,Nothing)
                  | (i,t,Simple {}) <- ports ] ++
                [ mkPort (i,t,Just i_orig)
                  | (i_orig,_,Vector _ _ _ ais) <- ports,
                    (i,t) <- concatMap extractVTPairs ais ]

        param_arg_params =
            let mkParam (i,t,mv) =
                    let ps = filter (modifies i) pps
                        name = listToMaybe $ catMaybes $
                                 [ lookup i xs | PParg_param xs <- ps ]
                        param = Just (mkPortName emptyId Nothing name i)
                    in  (API i t mv Nothing name param)
            in  [ mkParam (i,t,Nothing)
                  | (i,t,Simple {}) <- params ] ++
                [ mkParam (i,t,Just i_orig)
                  | (i_orig,_,Vector _ _ _ ais) <- params,
                    (i,t) <- concatMap extractVTPairs ais ]

        all_arg_info = clk_arg_oscs ++ clk_arg_gates ++ rst_arg_ports ++
                       port_arg_ports ++ param_arg_params

    -- ---------------
    -- compute naming info for each the provided interface fields

        isClkField (_,t,_) = t == tClock
        isRstField (_,t,_) = t == tReset

        (clk_fs, other_fs) = partition isClkField ftps
        (rst_fs, _) = partition isRstField other_fs

    -- ---------------
    -- check that no arg port name clashes with another port name and
    -- check that no arg port name clashes with a Verilog keyword and
    -- check that each arg port name is a valid Verilog identifier

    -- We also check that param arguments do not clash, but note that
    -- XXX parameters will be referred to as "ports" in the error message

        arg_names = sort [ (getIdBaseString n, getAPIArgName api)
                         | api@(API { api_port = Just n }) <- all_arg_info ]
        arg_same_name = filter (\xs -> (length xs) > 1) $
                               groupBy (\(n1,_) (n2,_) -> n1 == n2) arg_names
        arg_kw_clash  = filter (\(n,_) -> n `elem` vKeywords) arg_names
        arg_bad_ident = filter (\(n,_) -> not (vIsValidIdent n)) arg_names
        emsgs0 = let mkErr xs =
                         let ns = [(n, getPosition i, getIdBaseString i)
                                       | (n,i) <- xs ]
                         in  (pos, EPortsSameName ns)
                 in  map mkErr arg_same_name
        emsgs1 = let mkErr (n,i) = (getPosition i, EPortKeywordClash n)
                 in  map mkErr arg_kw_clash
        emsgs2 = let mkErr (n,i) = (getPosition i, EPortNotValidIdent n)
                 in  map mkErr arg_bad_ident

    -- ---------------
    -- warn if a prefix is supplied but never used

        prefixes = [ osc_prefix, gate_prefix, rst_prefix ]
        uses_prefix (API _ _ _ (Just _) Nothing _) = True
        uses_prefix _                              = False
        osc_prefix_used = (any uses_prefix clk_arg_oscs) ||
                          -- output clocks use the prefix
                          (not (null clk_fs))
        gate_prefix_used = (any uses_prefix clk_arg_gates) ||
                           -- output clocks always have a gate (for now)
                          (not (null clk_fs))
        reset_prefix_used = (any uses_prefix rst_arg_ports) ||
                            -- output resets use the prefix
                            (not (null rst_fs))
        prefix_used = [ osc_prefix_used, gate_prefix_used, reset_prefix_used ]
        pfx_tuples = zip3 ["clock", "gate", "reset"] prefixes prefix_used
        wmsgs0 = [ (pos, WUnusedPrefix k pfx)
                 | (k,(Just pfx),False) <- pfx_tuples
                 ]

    -- ---------------
    -- warn if gate_all_clocks is overridden on every clock

        -- output clocks are always gated (for now), so they are not
        -- included in this check

        all_gated = any null [ is | PPgate_input_clocks is <- pps ]
        no_ports  = null (mapMaybe api_port clk_arg_gates)
        wmsgs1    = if (all_gated && no_ports)
                    then [(pos, WGateAllClocksIgnored)]
                    else []

    -- ---------------
    -- compute the result:
    -- a mapping from module argument port names to the types

        -- for now, just args and inouts (no clock, reset, or param)
        porttypes = [ (n,t) |( API { api_port = Just n,
                                     api_type = t }) <- port_arg_ports ]
        result = porttypes

    -- ---------------
    -- report any errors or warnings

        -- report all errors, since none trump any others
        emsgs = emsgs0 ++ emsgs1 ++ emsgs2

        wmsgs = wmsgs0 ++ wmsgs1

    in  if (null emsgs)
        then if (null wmsgs)
             then EMResult result
             else EMWarning wmsgs result
        else EMError emsgs


-- ==============================
