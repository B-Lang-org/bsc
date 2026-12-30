namespace import ::Bluetcl::*

puts [flags set {-verilog}]
puts [module load sysImportActionValue]

puts {----------}

foreach inst [submodule porttypes sysImportActionValue] {
    puts [lrange $inst 0 1]
    foreach p [lindex [lindex $inst 2] 1] {
        puts "  $p"
    }
}

puts {----------}
