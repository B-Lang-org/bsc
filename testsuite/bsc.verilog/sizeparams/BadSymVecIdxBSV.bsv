// Negative tests for symbolic-width dynamic array indexing:
//   - Static for-loop over a size parameter inside a fixed-length Vector
//     reports G0013 at the loop condition.
//   - Dynamic select and dynamic update on a symbolic-length Vector report G0013.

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

interface SymLenIdxIfc#(numeric type n);
   method Bit#(8) rd(Bit#(TMax#(1, TLog#(n))) idx);
endinterface

(* synthesize *)
module mkBadSymLenIdx(SymLenIdxIfc#(n))
   provisos (Add#(1, _n, n));
   Reg#(Vector#(n, Bit#(8))) r <- mkRegU;
   method Bit#(8) rd(Bit#(TMax#(1, TLog#(n))) idx) = r[idx];
endmodule

interface SymLenUpdIfc#(numeric type n);
   method Action upd(Bit#(TMax#(1, TLog#(n))) idx, Bit#(8) val);
endinterface

(* synthesize *)
module mkBadSymLenUpd(SymLenUpdIfc#(n))
   provisos (Add#(1, _n, n));
   Reg#(Vector#(n, Bit#(8))) r <- mkRegU;
   method Action upd(Bit#(TMax#(1, TLog#(n))) idx, Bit#(8) val);
      Vector#(n, Bit#(8)) v = r;
      v[idx] = val;
      r <= v;
   endmethod
endmodule
