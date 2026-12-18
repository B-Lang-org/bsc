package NotImply_Log_LowerBound;

// requires 2^q <= x
function Bit#(x) needsLowerBound(Bit#(x) v, Bit#(q) w)
   provisos (Max#(TExp#(q), x, x));
   return v;
endfunction

// Log rounds up: x = 3 gives q = 2, and 2^2 <= 3 is false,
// so the proviso of needsLowerBound does not follow
function Bit#(x) f(Bit#(x) v, Bit#(q) w) provisos (Log#(x, q));
   return needsLowerBound(v, w);
endfunction

endpackage
