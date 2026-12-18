namespace import ::Bluetcl::*

# Every port of a module, every port of its instances and every
# CAN_FIRE/WILL_FIRE signal that the generated Verilog declares must
# have an entry in the wire type map.  The map may hold more names than
# the Verilog has: it lists candidates for both backends.

flags set {-verilog}
module load mkPortsTop

# The {kind name} pairs of the input, output, wire and reg declarations
# of a generated Verilog file.
proc verilogNames { path } {
    set fh [open $path r]
    set text [read $fh]
    close $fh
    regsub -all -line {//.*$} $text {} text
    set names {}
    foreach stmt [split $text ";"] {
        if {[regexp {^\s*(input|output|wire|reg)\M\s*(\[[^]]*\])?(.*)$} $stmt -> kind range rest]} {
            foreach name [split $rest ","] {
                lappend names $kind [string trim $name]
            }
        }
    }
    return $names
}

proc checkModule { mod } {
    set types [dict create]
    foreach e [module wiretypemap $mod] {
        dict lappend types [lindex $e 0] [lindex $e 1]
    }
    set found {}
    set missing {}
    foreach {kind name} [verilogNames $mod.v] {
        set isPort [expr {$kind eq "input" || $kind eq "output"}]
        set isInstPort [expr {[string first "\$" $name] >= 0 && ![string match MUX_* $name]}]
        set isFire [regexp {^(CAN|WILL)_FIRE_} $name]
        if { !($isPort || $isInstPort || $isFire) } continue
        if { [dict exists $types $name] } {
            lappend found "$name : [join [dict get $types $name] { | }]"
        } else {
            lappend missing $name
        }
    }
    puts "##### $mod"
    foreach line [lsort -unique $found] { puts "  $line" }
    if { [llength $missing] > 0 } {
        error "FAIL: $mod: Verilog names without a wire type: [lsort -unique $missing]"
    }
    puts "PASS: $mod: all [llength [lsort -unique $found]] names have a wire type"
    return $types
}

checkModule mkPortsLeaf
set top [checkModule mkPortsTop]

# A method with several copies has numbered ports only.
foreach name {m$A m$B m$ENABLE m$ADDR m$DOUT m.A m.ENABLE m.DOUT} {
    if { [dict exists $top $name] } {
        error "FAIL: mkPortsTop: $name is not a port of the instance"
    }
}
puts "PASS: mkPortsTop: no unnumbered name for a method with several copies"
