source helpers.tcl
bpackage load ArgumentMuxTypes

set mod mkArgumentMuxTypes
set candidates [loadCandidates $mod]
set declared [declaredNames $mod]
set flag ArgumentMuxTypes.Flag
foreach wire {first_value second_value MUX_sink$put_1__VAL_1 MUX_sink$put_1__VAL_2} {
    assertDeclared $mod $declared $wire
    assertHas $mod $candidates $wire $flag
}
# The controls have the width of the data type. They must exist, so that
# the check is not empty, and must not take the type.
foreach wire {EN_first EN_second CAN_FIRE_first WILL_FIRE_first
              CAN_FIRE_second WILL_FIRE_second sink$EN_put} {
    assertDeclared $mod $declared $wire
    assertHasNot $mod $candidates $wire $flag
}
assertReloads $mod
puts "PASS: emitted argument-mux inputs preserve the port type; controls and reload are correct"
