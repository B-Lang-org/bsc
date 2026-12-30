namespace import ::Bluetcl::*

# One name with two types: both are kept, in the order of their first
# occurrence, and no (name, type) pair is listed twice.

flags set {-sim}
module load mkWireTypeMapTwoTypes
set entries [module wiretypemap mkWireTypeMapTwoTypes]
if {[llength $entries] != [llength [lsort -unique $entries]]} {
    error "wiretypemap contains duplicate (name, type) entries"
}
set types {}
foreach entry $entries {
    if {[lindex $entry 0] eq "put_x"} { lappend types [lindex $entry 1] }
}
if {[llength $types] != 2} {
    error "expected two types for put_x, got: $types"
}
puts "put_x: [join $types { then }]"
