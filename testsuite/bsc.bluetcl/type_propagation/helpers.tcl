# Shared by the check scripts of this directory.
namespace import ::Bluetcl::*
flags set {-verilog}

# Type names are printed with "::" or with "." depending on the syntax mode.
proc normalize {ty} { return [string map {:: .} $ty] }

# The two syntax modes spell these types differently, too.
proc spelling {ty} {
    regsub {^Prelude\.(Bit|Int|UInt) ([0-9]+)$} $ty {\1#(\2)} ty
    regsub {^Prelude\.} $ty {} ty
    return $ty
}

# name -> list of candidate types, read from a freshly loaded module
proc loadCandidates {mod} {
    module clear
    module load $mod
    set candidates [dict create]
    foreach row [module wiretypecandidates $mod] {
        lassign $row name types
        set mapped {}
        foreach ty $types { lappend mapped [normalize $ty] }
        dict set candidates $name $mapped
    }
    return $candidates
}

# the names that the generated Verilog declares
proc declaredNames {mod} {
    set stream [open "$mod.v" r]
    set rtl [read $stream]
    close $stream
    regsub -all -line {//.*$} $rtl {} rtl
    set names {}
    foreach {all kind range list} [regexp -all -inline \
            {\m(output|input|inout|wire|reg)\M\s+(\[[^]]+\]\s+)?([^;]+);} $rtl] {
        foreach name [split $list ,] { lappend names [string trim $name] }
    }
    return $names
}

proc assertDeclared {mod declared wire} {
    if {$wire ni $declared} {
        error "FAIL $mod: $wire is not declared in the generated Verilog"
    }
}

proc assertHas {mod candidates wire ty} {
    if {![dict exists $candidates $wire] || $ty ni [dict get $candidates $wire]} {
        error "FAIL $mod: $wire should have the type $ty"
    }
}

proc assertHasNot {mod candidates wire ty} {
    if {[dict exists $candidates $wire] && $ty in [dict get $candidates $wire]} {
        error "FAIL $mod: $wire should not have the type $ty"
    }
}

proc assertReloads {mod} {
    set before [module wiretypecandidates $mod]
    module clear
    module load $mod
    if {[module wiretypecandidates $mod] ne $before} {
        error "FAIL $mod: the candidate sets changed after a reload of the .ba file"
    }
}
