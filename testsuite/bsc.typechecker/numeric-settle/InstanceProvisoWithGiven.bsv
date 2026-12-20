package InstanceProvisoWithGiven;

// The proviso of the instance, Add#(n, n, m), can only be proven by
// the SAT solver, from the given Mul#(n, 2, m).  The given
// Scale#(t1, t2) is not used, but it could unify with the wanted
// Scale#(Bit#(n), Bit#(m)), so the instance match is not final when
// its proviso is examined.

typeclass Scale#(type a, type b);
   function Bit#(8) scale(a x, b y);
endtypeclass

instance Scale#(Bit#(n), Bit#(m)) provisos (Add#(n, n, m));
   function scale(x, y) = 0;
endinstance

function Bit#(8) useScale(Bit#(n) x, Bit#(m) y, t1 z1, t2 z2)
   provisos (Mul#(n, 2, m), Scale#(t1, t2));
   return scale(x, y);
endfunction

endpackage
