namespace import ::Bluetcl::*

flags set -verilog
bpackage load ZeroWidthArgs
bpackage load ZeroWidthSplitPorts
puts "vsignals:"
foreach p [lsort [bpackage vsignals]] {
    puts "  $p"
}
module load sysZeroWidthArgs
puts "submod_mports_args:"
foreach sub [submodule full sysZeroWidthArgs] {
    set inst [lindex $sub 0]
    set mod  [lindex $sub 1]
    if { $mod eq "mkZeroWidthArgsSub" } {
        foreach field [lrange $sub 2 end] {
            if { [lindex $field 0] eq "mports" } {
                foreach mp [lsort [lindex $field 1]] {
                    puts "  $mp"
                }
            }
        }
    }
}
module load sysZeroWidthSplitPorts
puts "submod_mports_split:"
foreach sub [submodule full sysZeroWidthSplitPorts] {
    set inst [lindex $sub 0]
    set mod  [lindex $sub 1]
    if { $mod eq "mkZeroWidthSplitSub" } {
        foreach field [lrange $sub 2 end] {
            if { [lindex $field 0] eq "mports" } {
                foreach mp [lsort [lindex $field 1]] {
                    puts "  $mp"
                }
            }
        }
    }
}
