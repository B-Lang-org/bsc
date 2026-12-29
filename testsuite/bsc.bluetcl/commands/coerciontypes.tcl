namespace import ::Bluetcl::*
flags set {-verilog}
bpackage load CoercionTypes

# Nominal qualification is the only syntax difference for these two types.
# Check the same assertions in both Bluetcl output modes.
proc normalizedType {ty} { return [string map {:: .} $ty] }

proc assertShared {mod wantedTypes} {
    module load $mod
    set byWire [dict create]
    foreach entry [module wiretypecandidates $mod] {
        lassign $entry wire tys
        set normalized {}
        foreach ty $tys { lappend normalized [normalizedType $ty] }
        dict set byWire $wire $normalized
    }
    set shared {}
    dict for {wire tys} $byWire {
        set matches 1
        foreach ty $wantedTypes {
            if {$ty ni $tys} { set matches 0 }
        }
        if {$matches} { lappend shared $wire }
    }
    if {[llength $shared] == 0} {
        error "FAIL $mod: no wire carries all interpretations $wantedTypes; map=$byWire"
    }
    set stream [open "$mod.v" r]
    set rtl [read $stream]
    close $stream
    set declared {}
    foreach {declaration kind names} [regexp -all -inline -line \
        {^[ \t]*(wire|reg)[ \t]+(?:\[[^]]+\][ \t]+)?([^;]+);} $rtl] {
        foreach name [split $names ,] { lappend declared [string trim $name] }
    }
    foreach wire $shared {
        if {$wire ni $declared} {
            error "FAIL $mod: inferred shared wire $wire is absent from emitted RTL"
        }
    }
    puts "PASS $mod: one emitted wire retains both nominal types"
    return $shared
}

proc assertSingle {mod wire wanted} {
    module load $mod
    set byWire [dict create]
    foreach entry [module wiretypemap $mod] {
        lassign $entry name ty
        dict set byWire $name [normalizedType $ty]
    }
    if {![dict exists $byWire $wire] || [dict get $byWire $wire] ne $wanted} {
        error "FAIL $mod: $wire should have unambiguous type $wanted; map=$byWire"
    }
    puts "PASS $mod: legacy map refines $wire to $wanted"
}

foreach mod {mkCseTypes mkRepackTypes} {
    set shared [assertShared $mod {CoercionTypes.Nibbles CoercionTypes.TaggedPayload}]
    set legacy [dict create]
    foreach entry [module wiretypemap $mod] {
        lassign $entry wire ty
        dict set legacy $wire [normalizedType $ty]
    }
    foreach wire $shared {
        # Backend aliasing also exposes both interpretations on the register
        # inputs. Their declared nominal types remain the legacy preference.
        if {$mod eq "mkCseTypes" && $wire in {{ns$D_IN} {ts$D_IN}}} {
            set declared [expr {$wire eq {ns$D_IN} ? "CoercionTypes.Nibbles" : "CoercionTypes.TaggedPayload"}]
            if {[dict get $legacy $wire] ne $declared} {
                error "FAIL $mod: legacy map lost declared type $declared on $wire"
            }
            continue
        }
        if {[dict exists $legacy $wire] && [dict get $legacy $wire] in {CoercionTypes.Nibbles CoercionTypes.TaggedPayload}} {
            error "FAIL $mod: legacy map arbitrarily chose a type for $wire"
        }
    }
    puts "PASS $mod: legacy map avoids choosing ambiguous internal types"
}
assertSingle mkCancellationType result CoercionTypes.Nibbles
assertSingle mkForcedPack result CoercionTypes.Nibbles
assertSingle mkForcedUnpack x CoercionTypes.Nibbles
assertSingle mkForcedUnpack {x$Q_OUT} CoercionTypes.Nibbles
assertSingle mkForcedUnpack x.Q_OUT CoercionTypes.Nibbles
assertSingle mkLeafInputType upper_bits CoercionTypes.Nibbles
assertSingle mkConstantType result CoercionTypes.Nibbles

# The candidates of one wire, with nominal types in the common spelling.
proc candidatesOf {mod wire} {
    module load $mod
    foreach entry [module wiretypecandidates $mod] {
        lassign $entry name tys
        if {$name eq $wire} {
            set normalized {}
            foreach ty $tys { lappend normalized [normalizedType $ty] }
            return $normalized
        }
    }
    error "FAIL $mod: no candidates for $wire"
}

# A wire that no coercion read keeps its declared type as its only candidate.
proc assertNoNominal {mod wire} {
    set tys [candidatesOf $mod $wire]
    if {[llength $tys] != 1 || [string match CoercionTypes.* [lindex $tys 0]]} {
        error "FAIL $mod: $wire should have no nominal candidate; candidates=$tys"
    }
    puts "PASS $mod: $wire has no nominal candidate"
}

# An observation belongs to a wire, not to a value: a literal with the same
# bits as a typed literal, or as a typed reset value, stays untyped.
assertSingle mkConstantPair typed CoercionTypes.Nibbles
assertNoNominal mkConstantPair plain
assertSingle mkZeroReset value CoercionTypes.Nibbles
assertNoNominal mkZeroReset status
# Leaves other than ports: a module parameter, and the value of a submodule
# method that takes an argument.
assertSingle mkParameterType result CoercionTypes.Nibbles
assertSingle mkMethodArgumentType mem.DOUT CoercionTypes.Nibbles
assertSingle mkMethodArgumentType {mem$DOUT} CoercionTypes.Nibbles
# One-bit coercions are not held by the evaluator.
assertSingle mkOneBitType twice_b CoercionTypes.Switch

# With -keep-method-conds the evaluator rewrites method values to record
# positions; the rewritten value stands for the same wire.
bpackage load CoercionMethodConds
proc assertMethodConds {wire} {
    module load mkMethodCondsType
    foreach entry [module wiretypemap mkMethodCondsType] {
        lassign $entry name ty
        if {$name eq $wire && [normalizedType $ty] eq "CoercionMethodConds.Nibbles"} {
            puts "PASS mkMethodCondsType: legacy map refines $wire under -keep-method-conds"
            return
        }
    }
    error "FAIL mkMethodCondsType: $wire should have type CoercionMethodConds.Nibbles"
}
assertMethodConds src_ext.DOUT

module load mkRepackTypes
set before [module wiretypecandidates mkRepackTypes]
module clear
module load mkRepackTypes
if {[module wiretypecandidates mkRepackTypes] ne $before} {
    error "FAIL: source types changed after reloading the serialized module"
}
puts "PASS: candidate types survive clearing and reloading the .ba file"
