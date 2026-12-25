module ARemoveAssumps(aRemoveAssumps, svaTwin) where

import ASyntax
import ASyntaxUtil
import ErrorUtil(internalError)
import Flags(Flags, svaRuntimeChecks)
import Id(getIdString)
import PPrint
import PreIds(idSvaRuntimeCheck)

-- XXX value method assumptions
aRemoveAssumps :: APackage -> APackage
aRemoveAssumps = mapARules removeAssumpRule

addAssumpPred :: AExpr -> AAction -> AAction
addAssumpPred p f@(AFCall { aact_args = (c:es) }) = f'
  where f' = f { aact_args = (c':es) }
        c' = aAnd p c
addAssumpPred p t@(ATaskAction { aact_args = (c:es) }) = t'
  where t' = t { aact_args = (c':es) }
        c' = aAnd p c
-- XXX method calls are not allowed in assumptions
addAssumpPred _ a = internalError ("ARemoveAssumps.addAssumpPred unexpected: " ++ ppReadable a)

-- With -sva-runtime-checks, the runtime checks inserted by BSC (reporting
-- R0001 and R0002) get a twin with the same condition and message, which
-- Verilog generation turns into an assertion that the check never fires.
-- AState adds the twins when it makes the foreign calls of the Verilog
-- module: the APackage, which is also what the .ba file holds for Bluesim,
-- has none.
svaTwin :: Flags -> AAction -> [AAction]
svaTwin flags f@(AFCall { aact_assump = True })
    | svaRuntimeChecks flags =
        [f { aact_objid = idSvaRuntimeCheck,
             afcall_fun = getIdString idSvaRuntimeCheck }]
svaTwin _ _ = []

getAssumpActions :: AAssumption -> [AAction]
getAssumpActions (AAssumption p as) = map (addAssumpPred p) as

removeAssumpRule :: ARule -> ARule
removeAssumpRule r@(ARule { arule_actions = as,
                            arule_assumps = asmps }) = r'
  where r' = r { arule_actions = as', arule_assumps = [] }
        as' = as ++ assump_actions
        assump_actions = concatMap getAssumpActions asmps

