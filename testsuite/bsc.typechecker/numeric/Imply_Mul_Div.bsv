package Imply_Mul_Div;

function Bit#(q) half(Bit#(x) v) provisos (Div#(x, 2, q));
   return 0;
endfunction

// x = 2*q, so x divided by 2 is q
function Bit#(q) f(Bit#(x) v) provisos (Mul#(q, 2, x));
   return half(v);
endfunction

endpackage
