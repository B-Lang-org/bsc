package Imply_Div_UpperBound;

// requires x <= 2*q
function Bit#(x) needsUpperBound(Bit#(x) v, Bit#(q) w)
   provisos (Max#(x, TMul#(q, 2), TMul#(q, 2)));
   return v;
endfunction

// Div rounds up, so Div#(x,2,q) implies x <= 2*q
// (if it rounded down, x = 5 and q = 2 would be a counterexample)
function Bit#(x) f(Bit#(x) v, Bit#(q) w) provisos (Div#(x, 2, q));
   return needsUpperBound(v, w);
endfunction

endpackage
