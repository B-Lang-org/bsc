package NotImply_Div_Bound;

// requires a <= 5
function Bit#(5) atMostFive(Bit#(a) v) provisos (Max#(a, 5, 5));
   return 0;
endfunction

// Div#(x,2,q) puts no bound on x (x = 6 and q = 3 satisfy it),
// so the proviso of atMostFive does not follow
function Bit#(5) f(Bit#(x) v) provisos (Div#(x, 2, q));
   return atMostFive(v);
endfunction

endpackage
