package SuperclassCycleMiss;

// A goal whose class is not among the superclasses of the given, which
// lie on a cycle: the search ends and the missing proviso is reported.

typeclass CycA#(type t) provisos (CycB#(t));
   function t useA(t x);
endtypeclass

typeclass CycB#(type t) provisos (CycA#(t));
   function t useB(t x);
endtypeclass

function Bool same(t x) provisos (CycA#(t)) = (x == x);

endpackage
