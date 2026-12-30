source [file join [file dirname [info script]] helpers.tcl]
bpackage load PrimitiveTypes
# The two syntax modes spell these types differently.
proc spelling {ty} {
    regsub {^Prelude\.(Bit|Int|UInt) ([0-9]+)$} $ty {\1#(\2)} ty
    regsub {^Prelude\.} $ty {} ty
    return $ty
}
proc loadTyped {mod} {
    set candidates [dict create]
    dict for {name types} [loadCandidates $mod] {
        set spelled {}
        foreach ty $types { lappend spelled [spelling $ty] }
        dict set candidates $name $spelled
    }
    set stream [open "$mod.v" r]; set rtl [read $stream]; close $stream
    assertReloads $mod
    return [list $candidates $rtl]
}
proc requireType {mod candidates rtl wire wanted} {
    set pattern [format {\m(output|input|wire|reg)\M\s+(\[[^]]+\]\s+)?%s\s*[,;]} $wire]
    if {![regexp $pattern $rtl]} {error "Missing physical declaration $mod.$wire"}
    if {![dict exists $candidates $wire] || $wanted ni [dict get $candidates $wire]} {
        error "Missing $wanted on $mod.$wire"
    }
}
proc rejectType {mod candidates wire unwanted} {
    if {[dict exists $candidates $wire] && $unwanted in [dict get $candidates $wire]} {
        error "Unexpected $unwanted on $mod.$wire"
    }
}
foreach {mod wanted} {mkUIntPlain UInt#(16) mkIntPlain Int#(16) mkUIntObserved UInt#(16) mkIntObserved Int#(16)} {
    lassign [loadTyped $mod] candidates rtl
    if {![regexp {assign\s+(\S+)\s*=\s*result_a\s*\+\s*result_b\s*;} $rtl _ sum]} {
        error "Missing physical sum helper in $mod"
    }
    requireType $mod $candidates $rtl $sum $wanted
    puts "PASS $mod: the physical intermediate sum has $wanted"
}
set mod mkNumericUnion
lassign [loadTyped $mod] candidates rtl
if {![regexp {assign\s+(\S+)\s*=\s*result_a\s*\+\s*result_b\s*;} $rtl _ sum]} {error "Missing shared sum"}
foreach ty {Int#(16) UInt#(16)} {requireType $mod $candidates $rtl $sum $ty}
puts "PASS: a CSE-shared sum retains both numeric interpretations"
set mod mkPrimitiveBool
lassign [loadTyped $mod] candidates rtl
if {![regexp {assign\s+(\S+)\s*=\s*choose_a\s*==\s*choose_b\s*&&} $rtl _ condition]} {
    error "Missing physical Boolean predicate helper"
}
requireType $mod $candidates $rtl $condition Bool
puts "PASS: physical logical predicate has Bool without explicit pack"
foreach {mod wanted} {mkRawWideProduct Bit#(32) mkUnsignedWideProduct UInt#(32)} {
    lassign [loadTyped $mod] candidates rtl
    requireType $mod $candidates $rtl result $wanted
    rejectType $mod $candidates result Int#(32)
}
puts "PASS: full-width raw multiplication never invents a signed result"
set mod mkPrimitiveRawBit
lassign [loadTyped $mod] candidates rtl
requireType $mod $candidates $rtl result Bit#(1)
foreach ty {Bool Int#(1) UInt#(1)} {rejectType $mod $candidates result $ty}
set mod mkPrimitiveRawAdd
lassign [loadTyped $mod] candidates rtl
requireType $mod $candidates $rtl result Bit#(16)
foreach ty {Int#(16) UInt#(16)} {rejectType $mod $candidates result $ty}
set mod mkPrimitiveShift
lassign [loadTyped $mod] candidates rtl
requireType $mod $candidates $rtl result Int#(16)
requireType $mod $candidates $rtl result_amount Bit#(4)
foreach ty {Int#(4) UInt#(4)} {rejectType $mod $candidates result_amount $ty}
puts "PASS: raw-bit controls and shift amounts remain separate; all modules reload"
# The single-type map keeps an observed source type when a primitive operator
# adds an interpretation of the same wire.
set mod mkObservedBesidePrimitive
lassign [loadTyped $mod] candidates rtl
set single [dict create]
foreach row [module wiretypemap $mod] {
    lassign $row name ty
    dict set single $name [spelling [normalize $ty]]
}
foreach {wire observed added} {twice_b PrimitiveTypes.Switch Bool below_n PrimitiveTypes.Nibbles UInt#(8)} {
    requireType $mod $candidates $rtl $wire $observed
    requireType $mod $candidates $rtl $wire $added
    if {[dict get $single $wire] ne $observed} {
        error "FAIL $mod: the single type of $wire is [dict get $single $wire], not $observed"
    }
}
puts "PASS $mod: an observed type stays the single type beside a primitive interpretation"
