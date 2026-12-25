# bluetcl finds the Bluespec directory from where it is installed. Start a
# second bluetcl on this script with $BLUESPECDIR unset, through a symbolic
# link, and with $BLUESPECDIR empty and naming a directory that does not
# exist, and check that each one finds the directory this bluetcl is using.

if {[lindex $argv 0] eq "report"} {
    puts $env(BLUESPECDIR)
    exit
}

set exe [info nameofexecutable]
set dir $env(BLUESPECDIR)

proc check {what cmd} {
    global dir
    if {[catch {exec $cmd [info script] report 2>/dev/null} found]} {
        puts "$what: failed: $found"
    } elseif {[file normalize $found/Libraries] eq [file normalize $dir/Libraries]} {
        puts "$what: same"
    } else {
        puts "$what: using '$dir', found '$found'"
    }
}

unset env(BLUESPECDIR)
check unset $exe

set link [file join [pwd] bluespecdir.link]
file delete $link
file link -symbolic $link $exe
check symlink $link
file delete $link

set env(BLUESPECDIR) ""
check empty $exe

set env(BLUESPECDIR) /nonexistent
check elsewhere $exe
