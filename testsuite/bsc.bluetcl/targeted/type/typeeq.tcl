namespace import ::Bluetcl::*

puts [bpackage load TypeEqAlias]

puts {----------}

puts [type full {TypeEq#(Bool, Bool)}]

puts {----------}

puts [type full {TypeEq#("hello", "hello")}]

puts {----------}

puts [type full SatDict]
