package Imply_Log_LowerBound;

// requires 2^q <= 2*x
function Bit#(x) needsLowerBound(Bit#(x) v, Bit#(q) w)
   provisos (Max#(TExp#(q), TMul#(2, x), TMul#(2, x)));
   return v;
endfunction

// Log#(x,q) gives the least q with x <= 2^q, so 2^q <= 2*x
// (without "least", q could be any larger number)
function Bit#(x) f(Bit#(x) v, Bit#(q) w) provisos (Log#(x, q));
   return needsLowerBound(v, w);
endfunction

endpackage
