# bluetcl hands its command line to Tcl. Start a second bluetcl on this
# script and check that Tcl is given the path bluetcl was started with and
# the arguments unchanged.

if {[lindex $argv 0] eq "report"} {
    binary scan [encoding convertto [encoding system] [lindex $argv 1]] H* hex
    puts [info nameofexecutable]
    puts $hex
    exit
}

set exe [info nameofexecutable]
set arg caf[format %c 233]
binary scan [encoding convertto [encoding system] $arg] H* sent

# Started by its full path with a PATH that cannot find it, and in a locale
# that cannot decode the argument.
set env(PATH) /nonexistent
set env(LC_ALL) C
lassign [split [exec $exe [info script] report $arg 2>/dev/null] \n] reported received

if {$exe ne "" && [file normalize $reported] eq [file normalize $exe]} {
    puts "executable: same"
} else {
    puts "executable: started as '$exe', reported as '$reported'"
}
if {$received eq $sent} {
    puts "argument: same"
} else {
    puts "argument: sent $sent, received $received"
}
