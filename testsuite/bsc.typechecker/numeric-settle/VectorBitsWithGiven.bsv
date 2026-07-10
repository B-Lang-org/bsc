package VectorBitsWithGiven;

import Vector::*;

// The library instance of Bits for Vector leaves the numeric proviso
// Mul#(2, m, TAdd#(m, m)), which only the SAT solver can prove.  The
// unrelated given Bits#(t, sz) could unify with the wanted Bits
// predicate, so the instance match is not final when the proviso is
// examined.

function Bit#(TAdd#(m, m)) packPair(Vector#(2, Bit#(m)) v, t x)
   provisos (Bits#(t, sz));
   return pack(v);
endfunction

endpackage
