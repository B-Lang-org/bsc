// Negative test for symbolic-width dynamic array indexing:
//   - Static for-loop over a size parameter inside a fixed-length Vector
//     reports G0013 at the loop condition.

import Vector::*;

interface MisIfc#(numeric type w);
   method Bit#(8) sel(Bit#(w) idx);
endinterface

(* synthesize *)
module mkMisattr(MisIfc#(w))
   provisos (Add#(1, _w, w));
   function Vector#(4, Bit#(8)) buildVec();
      Vector#(4, Bit#(8)) v = replicate(0);
      for (Integer i = 0; i < valueOf(w); i = i + 1)
         v[0] = v[0] + 1;
      return v;
   endfunction
   method Bit#(8) sel(Bit#(w) idx) = buildVec()[idx];
endmodule
