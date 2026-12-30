package CommViaSuper;

// The commuted form of a numeric given that is reached through a
// superclass: Add#(y, x, z) from the superclass Add#(x, y, z) of AddUp.

typeclass AddUp#(numeric type x, numeric type y, numeric type z)
   provisos (Add#(x, y, z));
endtypeclass

function Bit#(z) cat2(Bit#(y) p, Bit#(x) q) provisos (Add#(y, x, z)) = {p, q};

function Bit#(z) swapped(Bit#(x) q, Bit#(y) p) provisos (AddUp#(x, y, z)) = cat2(p, q);

endpackage
