// SymVecManyUpdBSV: sixteen static updates in a row on a symbolic-length Vector.
//
// The module under test has a numeric size parameter and is synthesized.
// The expected output is the output of this source compiled with
// -D NOSYNTH, which elaborates the module at each fixed size instead.
`define K 16
import Vector::*;

interface SymVecManyUpdBSVIfc#(numeric type n);
   method Vector#(n, Bit#(8)) m(Vector#(n, Bit#(8)) v, Bit#(8) x);
endinterface

`ifndef NOSYNTH
(* synthesize *)
`endif
module mkSymVecManyUpdBSV(SymVecManyUpdBSVIfc#(n)) provisos (Add#(16, _n, n));
   method Vector#(n, Bit#(8)) m(Vector#(n, Bit#(8)) v, Bit#(8) x);
      Vector#(n, Bit#(8)) r = v;
      for (Integer k = 0; k < `K; k = k + 1) r[k] = x + fromInteger(k);
      return r;
   endmethod
endmodule

(* synthesize *)
module sysSymVecManyUpdBSV();
   SymVecManyUpdBSVIfc#(16) q <- mkSymVecManyUpdBSV;
   SymVecManyUpdBSVIfc#(20) q20 <- mkSymVecManyUpdBSV;
   function Bit#(8) mk(Integer i) = fromInteger(i) * 8'h11;
   Vector#(16, Bit#(8)) v16 = genWith(mk);
   Vector#(20, Bit#(8)) v20 = genWith(mk);
   rule r;
      $display("n=16 m=%h", pack(q.m(v16, 8'hA0)));
      $display("n=20 m=%h", pack(q20.m(v20, 8'hA0)));
      $finish(0);
   endrule
endmodule
