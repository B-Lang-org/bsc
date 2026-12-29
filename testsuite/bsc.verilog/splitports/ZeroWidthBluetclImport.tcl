namespace import ::Bluetcl::*

flags set -verilog
module load sysZeroWidthBluetclImport
foreach sub [submodule full sysZeroWidthBluetclImport] {
    set inst [lindex $sub 0]
    set mod  [lindex $sub 1]
    if { $mod eq "VZeroAVLeaf" } {
        foreach field [lrange $sub 2 end] {
            set k [lindex $field 0]
            if { $k eq "mports" || $k eq "ports" } {
                puts "$inst $k: [lsort [lindex $field 1]]"
            }
        }
    }
}
