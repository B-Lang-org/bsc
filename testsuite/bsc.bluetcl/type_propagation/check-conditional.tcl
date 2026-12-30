source [file join [file dirname [info script]] helpers.tcl]
bpackage load ConditionalTypes

proc assertNominals {mod candidates wire wanted} {
    assertDeclared $mod [declaredNames $mod] $wire
    if {![dict exists $candidates $wire]} {
        error "FAIL $mod: physical output $wire has no candidate entry"
    }
    set actual {}
    foreach ty [dict get $candidates $wire] {
        if {$ty in {ConditionalTypes.Nibbles ConditionalTypes.TaggedPayload}} {
            lappend actual $ty
        }
    }
    if {[lsort -unique $actual] ne [lsort -unique $wanted]} {
        error "FAIL $mod $wire: wanted nominal set $wanted, got $actual"
    }
}

foreach mod {mkConditionalTypes mkConditionalCaseTypes} {
    set candidates [loadCandidates $mod]
    foreach wire {left middle right selected} {
        assertNominals $mod $candidates $wire {ConditionalTypes.Nibbles}
    }
    foreach wire {both predicate} { assertNominals $mod $candidates $wire {} }
    puts "PASS $mod: physical alternatives acquire the result layout; controls and wider concatenation do not"
}

set mod mkConditionalCseTypes
set candidates [loadCandidates $mod]
assertNominals $mod $candidates left {ConditionalTypes.Nibbles ConditionalTypes.TaggedPayload}
assertNominals $mod $candidates middle {ConditionalTypes.Nibbles ConditionalTypes.TaggedPayload}
assertNominals $mod $candidates right {ConditionalTypes.Nibbles ConditionalTypes.TaggedPayload}
assertNominals $mod $candidates selected {ConditionalTypes.Nibbles ConditionalTypes.TaggedPayload}
foreach wire {both predicate} { assertNominals $mod $candidates $wire {} }
puts "PASS $mod: shared physical branch joins both selections and their sibling candidates"

set mod mkConditionalBoundaries
set candidates [loadCandidates $mod]
foreach wire {joined added sliced selected} {
    assertNominals $mod $candidates $wire {ConditionalTypes.Nibbles}
}
foreach wire {highInput lowInput arithmeticInput wideInput predicate} {
    assertNominals $mod $candidates $wire {}
}
puts "PASS $mod: typed alternatives do not transfer whole-value layouts to operation inputs"

assertReloads $mod
puts "PASS: conditional candidate sets survive .ba reload"
