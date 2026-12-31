namespace import ::Bluetcl::*

puts [flags set {-verilog}]

puts {----------}

puts [module load mkRuleRel]

puts {----------}

# Predicate disjointness is recorded for rules that use a common submodule
foreach pair {{RL_c RL_d} {RL_d RL_c} {RL_c RL_e} {go RL_c}} {
    puts [rule rel mkRuleRel [lindex $pair 0] [lindex $pair 1]]
}

puts {----------}

# ... and not for other pairs
foreach pair {{RL_a RL_b} {RL_b RL_a} {RL_a RL_c} {RL_a go}} {
    puts [rule rel mkRuleRel [lindex $pair 0] [lindex $pair 1]]
}

puts {----------}

# A rule and itself, with and without a submodule
foreach pair {{RL_c RL_c} {RL_f RL_f}} {
    puts [rule rel mkRuleRel [lindex $pair 0] [lindex $pair 1]]
}

puts {----------}

# A module whose scheduling failed: the .ba file will load, but it will
# fail to load the .bo
if { [catch {puts [module load mkRuleRelErr]} fid] } {
    puts $fid
}

puts {----------}

foreach pair {{RL_c RL_d} {RL_a RL_c} {RL_u1 RL_u2} {RL_a RL_b}} {
    puts [rule rel mkRuleRelErr [lindex $pair 0] [lindex $pair 1]]
}

puts {----------}
