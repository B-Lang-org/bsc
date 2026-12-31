// SymVecRegIdxBSV: read and write of a register that holds a symbolic-length Vector, with
// an index of type Bit#(TMax#(1, TLog#(n))); one write is out of range.
//
// The module under test has a numeric size parameter and is synthesized.
// The expected output is the output of this source compiled with
// -D NOSYNTH, which elaborates the module at each fixed size instead.
import Vector::*;

interface SymVecRegIdxBSVIfc#(numeric type n);
   method Bit#(8) rd(Bit#(TMax#(1, TLog#(n))) idx);
   method Action upd(Bit#(TMax#(1, TLog#(n))) idx, Bit#(8) val);
   method Vector#(n, Bit#(8)) all();
endinterface

`ifndef NOSYNTH
(* synthesize *)
`endif
module mkSymVecRegIdxBSV(SymVecRegIdxBSVIfc#(n)) provisos (Add#(1, _n, n));
   function Bit#(8) ini(Integer i) = fromInteger(i) * 8'h11 + 8'h11;
   Reg#(Vector#(n, Bit#(8))) r <- mkReg(genWith(ini));
   method Bit#(8) rd(Bit#(TMax#(1, TLog#(n))) idx) = r[idx];
   method Action upd(Bit#(TMax#(1, TLog#(n))) idx, Bit#(8) val);
      Vector#(n, Bit#(8)) v = r;
      v[idx] = val;
      r <= v;
   endmethod
   method Vector#(n, Bit#(8)) all() = r;
endmodule

(* synthesize *)
module sysSymVecRegIdxBSV();
   SymVecRegIdxBSVIfc#(1) d1 <- mkSymVecRegIdxBSV;
   SymVecRegIdxBSVIfc#(3) d3 <- mkSymVecRegIdxBSV;
   Reg#(Bit#(3)) c <- mkReg(0);
   rule step;
      // the index of d3 runs 0, 1, 2, 3 and the index of d1 runs 0, 1;
      // the last value of each is out of range, so that write is dropped
      Bit#(2) i3 = truncate(c);
      Bit#(1) i1 = truncate(c);
      d3.upd(i3, 8'hA0 + zeroExtend(c));
      d1.upd(i1, 8'hB0 + zeroExtend(c));
      $display("c=%0d n=3 rd=%h all=%h", c, (i3 == 3) ? 8'h00 : d3.rd(i3), pack(d3.all));
      $display("c=%0d n=1 rd=%h all=%h", c, (i1 == 1) ? 8'h00 : d1.rd(i1), pack(d1.all));
      c <= c + 1;
      if (c == 5) $finish(0);
   endrule
endmodule
