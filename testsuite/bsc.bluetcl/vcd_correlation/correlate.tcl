namespace import ::Bluetcl::*

# The DejaGnu driver starts a fresh interpreter for each backend/map query.
# Maps are serialized as Tcl data, never as a script for the reader to eval.
switch [lindex $argv 0] {
    map {
        flags set {-verilog}
        set modName [lindex $argv 1]
        module load $modName
        foreach entry [module wiretypemap $modName] { puts $entry }
        exit
    }
    sim-maps {
        flags set {-sim}
        module load [lindex $argv 1]
        set maps [dict create]
        foreach {modName dutScope} [lindex $argv 2] {
            if {![dict exists $maps $modName]} {
                dict set maps $modName [module wiretypemap $modName]
            }
        }
        puts $maps
        exit
    }
    correlate {
        lassign [lrange $argv 1 end] topName modules veriVCD simVCD simTypeMap
        flags set {-verilog}
        module load $topName
    }
    selftest {
        # The procedures below, run on a fixture VCD and a map written
        # by hand (see selfTest at the end of this file).
        lassign {{} {} {} {}} modules veriVCD simVCD simTypeMap
        bpackage load Prelude
    }
    default { error "expected map, sim-maps, correlate, or selftest mode" }
}

# Verify wiretypemap matches actual VCD wires for both backends. Emit
# stable sorted output, querying each module map and parsing each VCD once.

# Parse VCD: returns list of {scope_path name width} tuples.  Only the
# declarations are read: the value changes after $enddefinitions are not.
proc parseVCD { path } {
    set fh [open $path r]
    set scopeStack {}
    set vars {}
    while {[gets $fh line] >= 0} {
        set toks [regexp -all -inline {\S+} [string trim $line]]
        if { [llength $toks] == 0 } continue
        set t0 [lindex $toks 0]
        if { $t0 eq "\$enddefinitions" } {
            break
        } elseif { $t0 eq "\$scope" } {
            lappend scopeStack [lindex $toks 2]
        } elseif { $t0 eq "\$upscope" } {
            set scopeStack [lrange $scopeStack 0 end-1]
        } elseif { $t0 eq "\$var" } {
            # VCD format: $var <type> <width> <id> <name> [range] $end
            # If <name> starts with `\` it's a VCD-escaped identifier;
            # strip the leading backslash to match wiretypemap keys.
            set width [lindex $toks 2]
            set vname [lindex $toks 4]
            if { [string index $vname 0] eq "\\" } {
                set vname [string range $vname 1 end]
            } elseif { [regexp {^(.+)\[(\d+):(\d+)\]$} $vname -> base msb lsb]
                       && abs($msb - $lsb) + 1 == $width } {
                # Some writers attach the range of the whole vector to
                # the name (x[7:0]).  A select of other bits is kept.
                set vname $base
            }
            lappend vars [list [join $scopeStack "."] $vname $width]
        }
    }
    close $fh
    return $vars
}

# Cache VCDs (we re-correlate per module)
set veriVars {}
if { [file exists $veriVCD] } {
    set veriVars [parseVCD $veriVCD]
}
set simVars {}
if { [file exists $simVCD] } {
    set simVars [parseVCD $simVCD]
}

# The interpreter's loaded package is Verilog. Bluesim observations must
# come from its own build, before Verilog-only liveness/name filtering.
set simTypeMaps [dict create]
if {[llength $simVars] > 0} {
    set fh [open $simTypeMap r]
    set simTypeMaps [read $fh]
    close $fh
}

# Lookup keys for a VCD variable.  A variable of the module's own scope
# has its bare name.  A variable of a sub-scope has the names qualified
# with the instance only: its bare name would find the signal of that
# name in the module itself, which is another signal.
proc candidateKeys { scope name dutScope } {
    if { $scope eq $dutScope } {
        return [list $name]
    }
    set relScope [string range $scope [expr {[string length $dutScope] + 1}] end]
    set keys [list "${relScope}.${name}" "${relScope}\$${name}"]
    if { $name eq "Q_OUT" } { lappend keys $relScope }
    return $keys
}

# Bit width of a type, or "" when the type has none (an interface, say).
set typeWidthCache [dict create]
proc typeWidth { typ } {
    global typeWidthCache
    if { ![dict exists $typeWidthCache $typ] } {
        set width ""
        if { $typ eq "Clock" || $typ eq "Reset" } {
            set width 1
        } elseif { ![catch {type full $typ} info] } {
            foreach item $info {
                if { [lindex $item 0] eq "width" } { set width [lindex $item 1] }
            }
        }
        dict set typeWidthCache $typ $width
    }
    return [dict get $typeWidthCache $typ]
}

# Correlate VCD vars (within the given scope) with the typeDict,
# print stable summary, return {hit count, mismatch count}
proc correlate { label vars dutScope typeDict } {
    set hits {}
    set hitCount 0
    set comparedCount 0
    set mismatches {}
    foreach v $vars {
        lassign $v scope name width
        if { $scope ne $dutScope && ![string match "${dutScope}.*" $scope] } {
            continue
        }
        foreach k [candidateKeys $scope $name $dutScope] {
            if { [dict exists $typeDict $k] } {
                # A name can have several types.  Those of another width
                # than the VCD variable are not this signal.
                set fitting {}
                set compared 0
                foreach typ [dict get $typeDict $k] {
                    set typeWidth [typeWidth $typ]
                    if { $typeWidth eq "" } {
                        lappend fitting $typ
                    } elseif { $typeWidth == $width } {
                        lappend fitting $typ
                        set compared 1
                    }
                }
                if { [llength $fitting] == 0 } {
                    lappend mismatches \
                        "$k is $width bits in the VCD; map types: [join [dict get $typeDict $k] {, }]"
                } else {
                    # A VCD declaration is one hit even if the map
                    # contains several type interpretations for it.
                    incr hitCount
                    incr comparedCount $compared
                    foreach typ $fitting {
                        lappend hits [list $k $typ]
                    }
                }
                break
            }
        }
    }
    puts "=== $label ==="
    puts "  hits:    $hitCount (width compared: $comparedCount)"
    # NOTE: misses/ignored counts are intentionally omitted from the
    # baselined output. They reflect how many *other* wires the VCD
    # contains that we have no candidate for -- a number that varies
    # by iverilog version (iverilog 12 dumps more derived/intermediate
    # wires than 11) without changing anything about correlation
    # correctness. The matched-wires list (below) is the stable signal.
    puts "  matched wires (sorted):"
    foreach h [lsort -unique $hits] {
        puts "    [lindex $h 0] : [lindex $h 1]"
    }
    foreach m [lsort -unique $mismatches] {
        puts "  MISMATCH: $m"
    }
    return [list $hitCount [llength $mismatches]]
}

# A module's map is shared by all of its instances. Cache it once,
# even when the same module appears at many different scopes.
set typeDictCache [dict create]
proc typeDictFor { modName backend } {
    global typeDictCache simTypeMaps
    set cacheKey [list $backend $modName]
    if { ![dict exists $typeDictCache $cacheKey] } {
        set typeDict [dict create]
        if {$backend eq "Bluesim"} {
            set entries [dict get $simTypeMaps $modName]
        } else {
            set entries [module wiretypemap $modName]
        }
        foreach entry $entries {
            dict lappend typeDict [lindex $entry 0] [lindex $entry 1]
        }
        dict for {name types} $typeDict {
            dict set typeDict $name [lsort -unique $types]
        }
        dict set typeDictCache $cacheKey $typeDict
    }
    return [dict get $typeDictCache $cacheKey]
}

# Self-test of the procedures above.  The fixture has a name with two
# types (the width chooses), a vector whose range is attached to the
# name, a variable whose width no type of the map has, a child variable
# named like a signal of the parent, and a scope without map entries.
proc selfTest { vcd } {
    set typeDict [dict create \
        x          {Bool} \
        both       {Bit#(4) Bit#(8)} \
        spaced     {UInt#(8)} \
        attached   {UInt#(8)} \
        narrow     {Bit#(8)} \
        child.x    {Bit#(16)} ]
    correlate "self-test" [parseVCD $vcd] main.top $typeDict
}
if { [lindex $argv 0] eq "selftest" } {
    selfTest [lindex $argv 1]
    exit
}

set totalHits 0
set totalMismatches 0
foreach { modName dutScope } $modules {
    puts "##### module: $modName  @  $dutScope #####"
    if { [llength $veriVars] > 0 } {
        lassign [correlate "Verilog" $veriVars $dutScope [typeDictFor $modName Verilog]] hitCount mismatchCount
        incr totalHits $hitCount
        incr totalMismatches $mismatchCount
    }
    if { [llength $simVars] > 0 } {
        lassign [correlate "Bluesim" $simVars $dutScope [typeDictFor $modName Bluesim]] hitCount mismatchCount
        incr totalHits $hitCount
        incr totalMismatches $mismatchCount
    }
    puts ""
}

puts "=== summary ==="
puts "  total VCD hits across all (module, scope) pairs: $totalHits"
if { $totalHits > 0 && $totalMismatches == 0 } {
    puts "RESULT: PASS"
} else {
    puts "RESULT: FAIL"
}
