// SymVecElemCondBSV: value methods that return a Vector (or a fold of it) in which one
// element reads a method with an implicit condition.
//
// The module under test has a numeric size parameter and is synthesized.
// The expected output is the output of this source compiled with
// -D NOSYNTH, which elaborates the module at each fixed size instead.
`define A
`define B
`define C
`define D
`define F
import Vector::*;
import FIFO::*;

interface SymVecElemCondBSVIfc#(numeric type n);
   method Action put(Bit#(8) x);
`ifdef A
   method Vector#(n, Bit#(8)) shifted();
`endif
`ifdef B
   method Action step();
   method Vector#(n, Bit#(8)) cur();
`endif
`ifdef C
   method Vector#(TAdd#(1, n), Bit#(8)) consed(Vector#(n, Bit#(8)) v);
`endif
`ifdef D
   method Vector#(n, Bit#(8)) upd0(Vector#(n, Bit#(8)) v);
`endif
`ifdef F
   method Bit#(8) sumWithFirst(Vector#(n, Bit#(8)) v);
`endif
endinterface

`ifndef NOSYNTH
(* synthesize *)
`endif
module mkSymVecElemCondBSV(SymVecElemCondBSVIfc#(n)) provisos (Add#(1, _n, n));
   FIFO#(Bit#(8)) f <- mkFIFO;
   Reg#(Vector#(n, Bit#(8))) rv <- mkReg(replicate(1));
   method Action put(Bit#(8) x) = f.enq(x);
`ifdef A
   method Vector#(n, Bit#(8)) shifted() = shiftInAt0(rv, f.first);
`endif
`ifdef B
   method Action step();
      rv <= shiftInAt0(rv, f.first);
      f.deq;
   endmethod
   method Vector#(n, Bit#(8)) cur() = rv;
`endif
`ifdef C
   method Vector#(TAdd#(1, n), Bit#(8)) consed(Vector#(n, Bit#(8)) v) = cons(f.first, v);
`endif
`ifdef D
   method Vector#(n, Bit#(8)) upd0(Vector#(n, Bit#(8)) v);
      Vector#(n, Bit#(8)) v1 = v;
      v1[0] = f.first;
      return v1;
   endmethod
`endif
`ifdef F
   method Bit#(8) sumWithFirst(Vector#(n, Bit#(8)) v);
      function Bit#(8) add(Bit#(8) a, Bit#(8) b) = a + b;
      return foldl(add, 0, shiftInAt0(v, f.first));
   endmethod
`endif
endmodule

(* synthesize *)
module sysSymVecElemCondBSV();
   SymVecElemCondBSVIfc#(1) q1 <- mkSymVecElemCondBSV;
   SymVecElemCondBSVIfc#(3) q3 <- mkSymVecElemCondBSV;
   Reg#(Bit#(4)) c <- mkReg(0);
   Vector#(1, Bit#(8)) v1 = cons(5, nil);
   Vector#(3, Bit#(8)) v3 = cons(5, cons(3, cons(1, nil)));
   rule tick; c <= c + 1; if (c == 5) $finish(0); endrule
   rule doPut (c == 2); q1.put(8'h10); q3.put(8'h20); endrule
`ifdef A
   rule a1 (c < 5); $display("c=%0d n=1 shifted=%h", c, pack(q1.shifted)); endrule
   rule a3 (c < 5); $display("c=%0d n=3 shifted=%h", c, pack(q3.shifted)); endrule
`endif
`ifdef B
   rule b1 (c < 5); q1.step; $display("c=%0d n=1 step", c); endrule
   rule b3 (c < 5); q3.step; $display("c=%0d n=3 step", c); endrule
   rule bc (c < 6); $display("c=%0d cur1=%h cur3=%h", c, pack(q1.cur), pack(q3.cur)); endrule
`endif
`ifdef C
   rule c1 (c < 5); $display("c=%0d n=1 consed=%h", c, pack(q1.consed(v1))); endrule
   rule c3 (c < 5); $display("c=%0d n=3 consed=%h", c, pack(q3.consed(v3))); endrule
`endif
`ifdef D
   rule d1 (c < 5); $display("c=%0d n=1 upd0=%h", c, pack(q1.upd0(v1))); endrule
   rule d3 (c < 5); $display("c=%0d n=3 upd0=%h", c, pack(q3.upd0(v3))); endrule
`endif
`ifdef F
   rule f1 (c < 5); $display("c=%0d n=1 sumWithFirst=%h", c, q1.sumWithFirst(v1)); endrule
   rule f3 (c < 5); $display("c=%0d n=3 sumWithFirst=%h", c, q3.sumWithFirst(v3)); endrule
`endif
endmodule
