// Compile-time provably-zero symbolic divisor must be rejected with G0059.

interface DivZeroIfc#(numeric type w);
   method Bit#(16) val;
endinterface

(* synthesize *)
module mkBadCompileDivZero(DivZeroIfc#(w))
   provisos (Add#(1, _w, w));
   method Bit#(16) val = fromInteger(quot(100, valueOf(w) - valueOf(w)));
endmodule
