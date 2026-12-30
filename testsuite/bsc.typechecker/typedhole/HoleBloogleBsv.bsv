package HoleBloogleBsv;

function Bit#(8) apply2(function Bit#(8) f(Bit#(8) x, Bit#(8) y));
   return f(1, 2);
endfunction

function Bit#(8) holeBloogleBsv();
   return apply2(__);
endfunction

endpackage
