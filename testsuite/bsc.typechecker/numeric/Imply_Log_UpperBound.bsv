package Imply_Log_UpperBound;

// requires x <= 2^q
function Bit#(x) needsUpperBound(Bit#(x) v, Bit#(q) w)
   provisos (Max#(x, TExp#(q), TExp#(q)));
   return v;
endfunction

// Log rounds up, so Log#(x,q) implies x <= 2^q
// (if it rounded down, x = 3 and q = 1 would be a counterexample)
function Bit#(x) f(Bit#(x) v, Bit#(q) w) provisos (Log#(x, q));
   return needsUpperBound(v, w);
endfunction

endpackage
