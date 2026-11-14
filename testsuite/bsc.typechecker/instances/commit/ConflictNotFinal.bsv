package ConflictNotFinal;

// For v = 3 the argument type is Bit#(4), which selects the first
// instance.  The conflict with the second instance is therefore not a
// final verdict on the proviso: it is reported as unresolved (T0031),
// not as a conflict with a selected instance (T0159).

typeclass D#(type a, type b) dependencies (a determines b);
   function b d(a x);
endtypeclass

instance D#(Bit#(4), Bool);
   function d(x) = True;
endinstance

instance D#(a, Bit#(8));
   function d(x) = 0;
endinstance

function Bool f(Bit#(TAdd#(v, 1)) x) = d(x);

endpackage
