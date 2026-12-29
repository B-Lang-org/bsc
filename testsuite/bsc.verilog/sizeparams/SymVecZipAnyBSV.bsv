// SymVecZipAnyBSV: zipWithAny of Vectors of different symbolic lengths.
//
// The module under test has a numeric size parameter and is synthesized.
// The expected output is the output of this source compiled with
// -D NOSYNTH, which elaborates the module at each fixed size instead.
import Vector::*;

interface SymVecZipAnyBSVIfc#(numeric type n);
   method Vector#(n, Bit#(8)) zw(Vector#(TAdd#(n, 2), Bit#(8)) a, Vector#(n, Bit#(8)) b);
   method Bit#(8) zf(Vector#(TAdd#(n, 2), Bit#(8)) a, Vector#(n, Bit#(8)) b);
endinterface

`ifndef NOSYNTH
(* synthesize *)
`endif
module mkSymVecZipAnyBSV(SymVecZipAnyBSVIfc#(n)) provisos (Add#(1, _n, n), Min#(TAdd#(n, 2), n, n), Max#(TAdd#(n, 2), n, TAdd#(n, 2)));
   function Bit#(8) add8(Bit#(8) x, Bit#(8) y) = x + y;
   method Vector#(n, Bit#(8)) zw(Vector#(TAdd#(n, 2), Bit#(8)) a, Vector#(n, Bit#(8)) b) = zipWithAny(add8, a, b);
   method Bit#(8) zf(Vector#(TAdd#(n, 2), Bit#(8)) a, Vector#(n, Bit#(8)) b);
      Vector#(n, Bit#(8)) z = zipWithAny(add8, a, b);
      return foldl(add8, 0, z);
   endmethod
endmodule

(* synthesize *)
module sysSymVecZipAnyBSV();
   SymVecZipAnyBSVIfc#(2) d <- mkSymVecZipAnyBSV;
   Vector#(4, Bit#(8)) a4 = genWith(fromInteger);
   Vector#(2, Bit#(8)) b2 = replicate(8'h10);
   rule r;
      $display("zw=%h zf=%h", pack(d.zw(a4, b2)), d.zf(a4, b2));
      $finish(0);
   endrule
endmodule
