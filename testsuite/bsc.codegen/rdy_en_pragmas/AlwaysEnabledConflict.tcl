namespace import ::Bluetcl::*

# The demoted always_enabled conflict of mkAEConflict (AlwaysEnabledConflict.bs)
# is recorded with the module's schedule warnings

flags set {-verilog}
module load mkAEConflict

foreach w [schedule warnings mkAEConflict] {
    puts [lindex $w 1]
}
