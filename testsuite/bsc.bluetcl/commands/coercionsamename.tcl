namespace import ::Bluetcl::*
flags set {-sim}
bpackage load CoercionSameName
module load mkSameName
# The 8-bit port is refined to the struct; the 4-bit wire is not.
foreach entry [lsort [module wiretypemap mkSameName]] {
    if {[lindex $entry 0] eq "put_x"} { puts $entry }
}
