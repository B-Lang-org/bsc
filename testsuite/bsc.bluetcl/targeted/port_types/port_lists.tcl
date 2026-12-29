namespace import ::Bluetcl::*

puts [flags set {-verilog}]
puts [module load sysPortLists]

puts {----------}

foreach p [module ports mkPortLists] { puts $p }

puts {----------}

foreach p [module porttypes mkPortLists] { puts $p }

puts {----------}

foreach inst [submodule porttypes sysPortLists] {
    puts [lrange $inst 0 1]
    foreach p [lindex [lindex $inst 2] 1] { puts $p }
}

puts {----------}
