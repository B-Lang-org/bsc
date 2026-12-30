source helpers.tcl

# Each data signal is declared in the generated Verilog and has every wanted
# type. Each control is declared too and has none of them.
proc check {mod data controls wanted} {
    set candidates [loadCandidates $mod]
    set declared [declaredNames $mod]
    foreach name $data {
        assertDeclared $mod $declared $name
        foreach ty $wanted { assertHas $mod $candidates $name $ty }
    }
    foreach name $controls {
        assertDeclared $mod $declared $name
        foreach ty $wanted { assertHasNot $mod $candidates $name $ty }
    }
    assertReloads $mod
    puts "PASS $mod: physical result/sibling candidates, controls, and serialized reload"
}
bpackage load CandidateSetFlow
check mkArrayFlow {left middle right selected} {index load_i EN_load} {CandidateSetFlow.Nibbles CandidateSetFlow.Tagged}
check mkOutputFlow {left middle right selected} {predicate load_p load_q EN_load} {CandidateSetFlow.Flag CandidateSetFlow.OtherFlag}
check mkCopyResultFlow {fromCopy0 fromCopy1} {load_a EN_load} {CandidateSetFlow.Flag}
bpackage load LateInlineTypes
foreach mod {mkLateCReg mkLateRWire} {
    check $mod {put_x put_y} {put_choose EN_put} {LateInlineTypes.Payload}
}
