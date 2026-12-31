// SymVecMethArgBSV: ActionValue and Action methods with arguments whose value or action
// condition is computed by a loop.
//
// The module under test has a numeric size parameter and is synthesized.
// The expected output is the output of this source compiled with
// -D NOSYNTH, which elaborates the module at each fixed size instead.
import Vector::*;

interface SymVecMethArgBSVIfc#(numeric type n);
   method ActionValue#(Bit#(8)) sumAndCount(Vector#(n, Bit#(8)) v);
   method Action setIfAny(Vector#(n, Bit#(8)) v, Bit#(8) x);
   method Bit#(8) cnt();
   method Bit#(8) last();
endinterface

`ifndef NOSYNTH
(* synthesize *)
`endif
module mkSymVecMethArgBSV(SymVecMethArgBSVIfc#(n)) provisos (Add#(1, _n, n));
   Reg#(Bit#(8)) calls <- mkReg(0);
   Reg#(Bit#(8)) r <- mkReg(0);
   method ActionValue#(Bit#(8)) sumAndCount(Vector#(n, Bit#(8)) v);
      calls <= calls + 1;
      function Bit#(8) step(Bit#(8) acc, Bit#(8) x) = (x[0] == 1) ? (acc + x + (x >> 1)) : (acc ^ x);
      return foldl(step, calls, v);
   endmethod
   method Action setIfAny(Vector#(n, Bit#(8)) v, Bit#(8) x);
      function Bool big(Bit#(8) e) = (e > 8'd9) && (e + x != 0);
      if (any(big, v)) r <= x;
   endmethod
   method Bit#(8) cnt() = calls;
   method Bit#(8) last() = r;
endmodule

(* synthesize *)
module sysSymVecMethArgBSV();
   SymVecMethArgBSVIfc#(3) d <- mkSymVecMethArgBSV;
   Reg#(Bit#(3)) c <- mkReg(0);
   function Bit#(8) mk(Integer i) = fromInteger(3 * i + 1) + zeroExtend(c) * 4;
   Vector#(3, Bit#(8)) v3 = genWith(mk);
   rule r;
      let s <- d.sumAndCount(v3);
      d.setIfAny(v3, s);
      $display("c=%0d sum=%h cnt=%h last=%h", c, s, d.cnt, d.last);
      c <= c + 1;
      if (c == 4) $finish(0);
   endrule
endmodule
