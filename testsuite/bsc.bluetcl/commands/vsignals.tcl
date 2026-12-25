namespace import ::Bluetcl::*

bpackage load VSignals

# "bpackage vsignals" gives a {method port} pair for each method port of
# every Verilog module in every loaded package, the libraries included,
# and in no useful order.  Show the pairs for this test's methods, sorted.
set pairs [list]
foreach pair [bpackage vsignals] {
    if { [string match vsig* [lindex $pair 0]] } { lappend pairs $pair }
}
puts [join [lsort $pairs] "\n"]
