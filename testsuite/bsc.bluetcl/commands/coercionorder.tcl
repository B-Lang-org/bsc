namespace import ::Bluetcl::*
flags set {-verilog}
# CoercionOrder declares another type named TaggedPayload. Loading it first
# must not change the order of the candidates of CoercionTypes.
bpackage load CoercionOrder
bpackage load CoercionTypes
module load mkCseTypes
set lists {}
foreach entry [module wiretypecandidates mkCseTypes] {
    lassign $entry wire tys
    if {[llength $tys] > 1 && [lsearch -glob $tys *TaggedPayload] >= 0} {
        lappend lists $tys
    }
}
foreach tys [lsort -unique $lists] { puts $tys }
