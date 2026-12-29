# usage: bluetcl check.tcl <mode> [-bh]
# Checks the declared wire types of DeclaredOnlyTypes.bsv, which is compiled
# beforehand in the given mode:
#   default  -verilog -elab
#   dollar   -verilog -elab -remove-dollar
#   sim      -sim -elab
#   staged   -verilog -elab-only (where the compiler has that flag)
namespace import ::Bluetcl::*
set mode [lindex $argv 0]
set rest [lrange $argv 1 end]
if {$mode ni {default dollar sim staged} || ($rest ne {} && $rest ne {-bh})} {
    error "usage: bluetcl check.tcl default|dollar|sim|staged ?-bh?"
}
if {$rest eq {-bh} && [syntax get] ne "Bluespec Haskell"} { syntax set bh }
set bh [expr {[syntax get] eq "Bluespec Haskell"}]
if {$mode eq "sim"} { flags set {-sim} } else { flags set {-verilog} }

# The two syntax modes print these types differently.
proc normalize {ty} {
    regsub {^Prelude\.Bit ([0-9]+)$} $ty {Bit#(\1)} ty
    regsub {^Prelude\.} $ty {} ty
    return $ty
}

# the names that the generated Verilog declares
proc declaredSignals {mod} {
    set f [open "$mod.v"]
    set text [read $f]
    close $f
    set names {}
    foreach line [split $text "\n"] {
        if {[regexp {^ *\m(?:input|output|wire|reg)\M +(.*); *$} $line -> declaration]} {
            regsub -all {\[[^]]*\]} $declaration {} declaration
            foreach name [split $declaration ,] { lappend names [string trim $name] }
        }
    }
    return $names
}

# Only a compile that generates Verilog has emitted names to follow.
set physical [expr {$mode in {default dollar}}]
foreach mod {mkDeclaredByteSink mkDeclaredOnlyTypes} {
    module load $mod
    set pairs [module wiretypecandidates $mod]
    set candidates [dict create]
    foreach row $pairs {
        lassign $row name types
        set mapped {}
        foreach ty $types { lappend mapped [normalize $ty] }
        dict set candidates $name $mapped
    }
    set single [dict create]
    set raw_single [dict create]
    foreach row [module wiretypemap $mod] {
        lassign $row name ty
        dict set raw_single $name $ty
        dict set single $name [normalize $ty]
    }
    if {$mod eq "mkDeclaredOnlyTypes"} {
        if {$mode eq "dollar"} {
            set expected {sink_get Bit#(8) sink_1put_payload Bit#(8) sink_EN_put Bool sink_put_payload Bit#(8)}
        } else {
            set expected {sink$get Bit#(8) sink$put_payload Bit#(8) sink$EN_put Bool sink_put_payload Bit#(8)}
        }
    } else {
        if {$mode eq "dollar"} {
            set expected {value_D_IN Bit#(8) value_EN Bool}
        } else {
            set expected {value$D_IN Bit#(8) value$EN Bool}
        }
    }
    if {$physical} { set declared [declaredSignals $mod] }
    foreach {name type} $expected {
        if {![dict exists $candidates $name] || $type ni [dict get $candidates $name]} {
            error "FAIL $mod: $name has no candidate $type"
        }
        if {![dict exists $single $name] || [dict get $single $name] ne $type} {
            error "FAIL $mod: $name should have the type $type"
        }
        set raw_expected [expr {$bh ? ($type eq "Bit#(8)" ? "Prelude.Bit 8" : "Prelude.$type") : $type}]
        if {[dict get $raw_single $name] ne $raw_expected} {
            error "FAIL $mod: $name raw syntax was '[dict get $raw_single $name]', expected '$raw_expected'"
        }
        if {$physical && $name ni $declared} {
            error "FAIL $mod: $name is not declared in the generated Verilog"
        }
    }
    module clear
    module load $mod
    if {$pairs ne [module wiretypecandidates $mod]} {
        error "FAIL $mod: the candidate sets changed after a reload of the .ba file"
    }
    module clear
    puts "PASS: $mode $mod declared types match the emitted names and survive reload"
}
