namespace import ::Bluetcl::*
flags set {-verilog}
bpackage load DeclaredNames

proc declaredSignals {mod} {
    set fh [open $mod.v r]
    set rtl [read $fh]
    close $fh
    set declared {}
    foreach {declaration kind names} [regexp -all -inline -line \
        {^[ \t]*(input|output|wire|reg)[ \t]+(?:\[[^]]+\][ \t]+)?([^;]+);} $rtl] {
        foreach name [split $names ,] { lappend declared [string trim $name] }
    }
    return $declared
}

# The package is compiled with -remove-dollar, so the generated Verilog
# spells sink$put_payload as sink_1put_payload beside the input port
# sink_put_payload.
foreach {mod expected} {
    mkDeclaredSink {value_D_IN value_EN}
    mkDeclaredNames {sink_get sink_1put_payload sink_EN_put sink_put_payload}
} {
    module load $mod
    set before [module wiretypecandidates $mod]
    set listed {}
    foreach row [module wiretypemap $mod] { lappend listed [lindex $row 0] }
    set physical [declaredSignals $mod]
    foreach wire $expected {
        if {$wire ni $physical} { error "$mod $wire is not physically declared" }
        if {$wire ni $listed} { error "$mod has no declared type for $wire" }
    }
    module clear
    module load $mod
    if {[module wiretypecandidates $mod] ne $before} {
        error "$mod candidate sets changed after serialized reload"
    }
    module clear
}
puts "PASS: declared types follow the emitted names in modules without observations"
