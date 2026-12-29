namespace import ::Bluetcl::*

puts [flags set {-verilog}]
puts [module load sysZeroSizeTypes]

puts {----------}

puts [submodule porttypes sysZeroSizeTypes]

puts {----------}

puts [module porttypes mkZeroSizeTypes_Sub]

puts {----------}
