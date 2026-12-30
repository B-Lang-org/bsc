source helpers.tcl
bpackage load MethodCopyTypes

set mod mkMethodCopyTypes
set candidates [loadCandidates $mod]
set declared [declaredNames $mod]
set cell MethodCopyTypes.Cell
# the address inputs of the shared copy of "sub"
set inputs {}
foreach wire $declared {
    if {[string match {MUX_rf$sub_*__VAL_*} $wire]} { lappend inputs $wire }
}
if {[llength $inputs] != 6} {
    error "FAIL $mod: expected six mux inputs for the address of sub, found [llength $inputs]"
}
foreach wire $inputs { assertHas $mod $candidates $wire $cell }
# the data output is plain bits
foreach wire $declared {
    if {[string match {MUX_out$write_*__VAL_*} $wire]} {
        assertHasNot $mod $candidates $wire $cell
    }
}
assertReloads $mod
puts "PASS $mod: the mux inputs of a numbered method copy have the type of its port"
