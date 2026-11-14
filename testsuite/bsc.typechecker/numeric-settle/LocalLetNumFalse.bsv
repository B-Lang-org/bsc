package LocalLetNumFalse;

// The numeric proviso of the local binding is false for every n > 0:
// n + n is not 3n.  It must still be reported.

function Bool sameAsTriple(Bit#(n) x, Bit#(TMul#(n, 3)) z);
   let y = ({x, x} == z);
   return y;
endfunction

endpackage
