package require Bluetcl
Bluetcl::flags set -verilog

# The ports of size-parameterized modules, with their size parameters, and
# the ports of their instances
foreach {top mod} {sysParamInoutBSV mkParamInout sysMultiParamHierBSV mkLeaf sysMultiParamHierBSV mkMid} {
    Bluetcl::module load $top
    puts "== module ports $mod"
    puts [Bluetcl::module ports $mod]
}
Bluetcl::module load sysMultiParamHierBSV
puts "== submodule full mkMid"
puts [Bluetcl::submodule full mkMid]
Bluetcl::module load sysParamInoutBSV
puts "== module porttypes mkParamInout"
puts [Bluetcl::module porttypes mkParamInout]
