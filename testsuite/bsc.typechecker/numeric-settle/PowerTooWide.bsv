// The solver has 32-bit numbers, so it cannot decide the equality of these two
// sizes.  The reduction of the inferred context leaves only the equality of
// the exponents, which the solver proves.
typedef struct { Bit#(1) dummy; } Proxy#(numeric type n);

function Bit#(TExp#(TAdd#(32, TMul#(2, TAdd#(n, 1))))) mkA(Proxy#(n) p) = 0;
function Bit#(TExp#(TAdd#(32, TAdd#(TMul#(2, n), 2)))) mkB(Proxy#(n) p) = 0;

function Bool same();
   function eq(p) = (mkA(p) == mkB(p));
   Proxy#(1) p1 = ?;
   return eq(p1);
endfunction
