source [file join [file dirname [info script]] helpers.tcl]
bpackage load LateRewriteTypes

# Each module returns the low half of one full-width value, and the late
# rewrites give that value a wire of its own. The second column names the
# other wires that take the layout of the value.
foreach {mod others} {
    mkSignedShiftSlice {}
    mkUnsignedShiftSlice {}
    mkSignedShiftConstSlice {}
    mkMuxSlice {result_x result_y}
    mkNegSlice {}
    mkShiftOperandSlice {}
} {
    set candidates [loadCandidates $mod]
    set declared [declaredNames $mod]
    set stream [open "$mod.v" r]; set rtl [read $stream]; close $stream
    if {![regexp {assign\s+result\s*=\s*(\S+)\[3:0\]\s*;} $rtl -> wire]} {
        error "FAIL $mod: the result is not the low half of a wire"
    }
    assertDeclared $mod $declared $wire
    set found {}
    if {[dict exists $candidates $wire]} {
        foreach ty [dict get $candidates $wire] { lappend found [spelling $ty] }
    }
    # Not the result, the shift count, the selector, a narrower wire or an
    # operand of the rewritten operator.
    foreach name $declared {
        if {$name ne $wire && $name ni $others} {
            assertHasNot $mod $candidates $name LateRewriteTypes.Payload
        }
    }
    set single {}
    foreach row [module wiretypemap $mod] {
        lassign $row name ty
        if {$name eq $wire} { set single [normalize $ty] }
    }
    if {$single ne "LateRewriteTypes.Payload"} {
        error "FAIL $mod: the single type of $wire should be the layout, not '$single'"
    }
    assertReloads $mod
    puts "PASS $mod: the full-width value has [lsort $found]"
}
