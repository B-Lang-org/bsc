package JoinCtxs_AddChain;

// Add# has three dependency rows; each zeroExtend brings a fresh middle
// argument, so the joins start in the second row with a non-empty unifier
// and continue with equal predicates
function Bit#(n) k(Bit#(m) x) provisos (Add#(m, p, n));
   Bit#(n) a1 = zeroExtend(x);
   Bit#(n) a2 = zeroExtend(x);
   Bit#(n) a3 = zeroExtend(x);
   Bit#(n) a4 = zeroExtend(x);
   return a1 | a2 | a3 | a4;
endfunction

function Bit#(n) k2(Bit#(m) x, Bit#(n) y);
   Bit#(n) a1 = zeroExtend(x);
   Bit#(n) a2 = zeroExtend(x);
   Bit#(n) a3 = zeroExtend(x) + y;
   Bit#(n) a4 = zeroExtend(x) + y + y;
   return a1 | a2 | a3 | a4;
endfunction

endpackage
