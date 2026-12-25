namespace import ::Bluetcl::*

# Coverage test: `module porttypes`, `module methods`, `module ports`
# and `module wiretypemap` on a module whose sub-interface methods have
# SplitPorts-collapsed arguments (Inner and Header structs each collapse
# to one packed-bits port) and split ones (Pair has a port per field).
#
# Verifies that the wiretypemap reports the source-level types for the
# collapsed wires (not their bit-packed representations), and that the
# internal registers / FIFOF that carry those types are visible too.

flags set {-verilog}
module load mkSplitPortsTest

puts "=== porttypes ==="
foreach e [lsort [module porttypes mkSplitPortsTest]] { puts "  $e" }

# `module methods` and `module ports` find each method of the source
# interface by its name, so the number of ports of an argument or a
# result does not change the hierarchy: the methods of the sub-interface
# stay nested and keep their ready methods.
puts "=== methods ==="
foreach e [module methods mkSplitPortsTest] { puts "  $e" }

puts "=== ports ==="
foreach e [module ports mkSplitPortsTest] { puts "  $e" }

puts "=== wiretypemap ==="
foreach e [lsort [module wiretypemap mkSplitPortsTest]] { puts "  $e" }

set tmap [module wiretypemap mkSplitPortsTest]
set typeDict [dict create]
foreach entry $tmap { dict lappend typeDict [lindex $entry 0] [lindex $entry 1] }

puts "=== assertions ==="

# A failed assertion is an error, so that the run itself fails.  Each
# of these names has one type.
proc assertType { dictName key expectPattern } {
    upvar $dictName d
    if { ![dict exists $d $key] } {
        error "FAIL: $key missing from wiretypemap"
    }
    set types [dict get $d $key]
    if { [llength $types] != 1 || ![string match $expectPattern [lindex $types 0]] } {
        error "FAIL: $key has the types '$types', expected one type matching '$expectPattern'"
    }
    puts "PASS: $key reports type ([lindex $types 0])"
}

# The types are printed in the syntax of the run: the test harness runs
# this script a second time with -bh.
if { [syntax get] eq "Bluespec Haskell" } {
    set bit16 "Prelude.Bit 16"
    set bit3  "Prelude.Bit 3"
} else {
    set bit16 "Bit#(16)"
    set bit3  "Bit#(3)"
}

# Sub-interface method args carry their source-level struct types
assertType typeDict sub_put_1    "*Inner*"
assertType typeDict sub_putHdr_1 "*Header*"

# Sub-interface value methods present with their declared types
assertType typeDict sub_get   "*Inner*"
assertType typeDict sub_count $bit16

# A split result and a split argument have one port per field, each
# with the type of the field
assertType typeDict sub_getPair_lo $bit3
assertType typeDict sub_swap_1_lo  $bit3
assertType typeDict sub_swap_lo    $bit3

# Internal-state submodule ports are visible with rich types
assertType typeDict last_inner.D_IN   "*Inner*"
assertType typeDict last_header.Q_OUT "*Header*"
assertType typeDict inflight.D_IN     "*Inner*"
