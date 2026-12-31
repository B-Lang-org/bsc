namespace import ::Bluetcl::*

bpackage load GadtConBuild
puts [type constr Expr]
puts [type full {Expr a}]
puts [join [bpackage search Expr] "\n"]
puts [type constr NatCmp]
puts [type full {NatCmp a b}]
bpackage load GadtMixedExBluetcl
puts [type full {MixedEx Bool}]
puts [type full {DropFirst Bool 8}]
bpackage load GadtWildCon
puts [type full {Pos_$IsPos#(4, a)}]
puts [type full {NatCmp_$NatLt#(3, 5, a, b, c)}]
bpackage load GadtWhereEnum
puts [type full Color]
