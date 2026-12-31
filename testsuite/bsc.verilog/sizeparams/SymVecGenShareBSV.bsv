// SymVecGenShareBSV: two loops that differ only in a free value are not shared.
//
// The module under test has a numeric size parameter and is synthesized.
// The expected output is the output of this source compiled with
// -D NOSYNTH, which elaborates the module at each fixed size instead.
import Vector::*;

interface SymVecGenShareBSVIfc#(numeric type n);
   method Vector#(n, Bit#(64)) idxs();
   method Vector#(n, Bit#(64)) uni();
endinterface

`ifndef NOSYNTH
(* synthesize *)
`endif
module mkSymVecGenShareBSV#(parameter Bit#(64) _cgv_0)(SymVecGenShareBSVIfc#(n)) provisos (Add#(1, _n, n));
   method Vector#(n, Bit#(64)) idxs() = genWith(fromInteger);
   method Vector#(n, Bit#(64)) uni() = replicate(_cgv_0);
endmodule

(* synthesize *)
module sysSymVecGenShareBSV();
   SymVecGenShareBSVIfc#(3) d <- mkSymVecGenShareBSV(64'h1111);
   rule r;
      $display("idxs=%h", pack(d.idxs));
      $display("uni =%h", pack(d.uni));
      $finish(0);
   endrule
endmodule
