// SymVecFoldUndetBSV: a fold whose seed comes from a system task and whose step has a
// don't-care arm keeps the mux.
//
// The module under test has a numeric size parameter and is synthesized.
// The expected output is the output of this source compiled with
// -D NOSYNTH, which elaborates the module at each fixed size instead.
import Vector::*;

interface SymVecFoldUndetBSVIfc#(numeric type n);
   method ActionValue#(Bit#(8)) run();
endinterface

`ifndef NOSYNTH
(* synthesize *)
`endif
module mkSymVecFoldUndetBSV(SymVecFoldUndetBSVIfc#(n)) provisos (Add#(1, _n, n));
   Reg#(Bool) doPop <- mkReg(False);
   Reg#(Vector#(n, Bit#(8))) rv <- mkReg(replicate(1));
   method ActionValue#(Bit#(8)) run();
      Bit#(8) ini = ?;
      if (doPop) begin
         let t <- $stime;
         ini = truncate(t);
      end
      function Bit#(8) step(Bit#(8) acc, Bit#(8) x) = doPop ? (acc + x) : ?;
      return foldl(step, ini, rv);
   endmethod
endmodule

(* synthesize *)
module sysSymVecFoldUndetBSV();
   SymVecFoldUndetBSVIfc#(2) d <- mkSymVecFoldUndetBSV;
   Reg#(Bit#(2)) c <- mkReg(0);
   rule r;
      let x <- d.run;
      $display("c=%0d run=%h", c, x);
      c <= c + 1;
      if (c == 1) $finish(0);
   endrule
endmodule
