source helpers.tcl
bpackage load ConstantPortTypes

set nibbles ConstantPortTypes.Nibbles
foreach mod {mkConstantArgument mkConstantMux mkConstantConditional} {
    set candidates [loadCandidates $mod]
    set declared [declaredNames $mod]
    foreach wire {typed typed$D_IN typedOut} {
        assertDeclared $mod $declared $wire
        assertHas $mod $candidates $wire $nibbles
    }
    # A signal with an equal constant value is not the typed signal.
    foreach wire {plain plain$D_IN plainOut constant} {
        assertDeclared $mod $declared $wire
        assertHasNot $mod $candidates $wire $nibbles
    }
    assertReloads $mod
    puts "PASS $mod: an equal constant gives no type to an unrelated signal"
}
