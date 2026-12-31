// SymVecLoopReadyBSV: implicit conditions of a loop body: a loop with no iteration at an
// instance needs none, and one element with a condition of its own.
//
// The module under test has a numeric size parameter and is synthesized.
// The expected output is the output of this source compiled with
// -D NOSYNTH, which elaborates the module at each fixed size instead.
`define M3
`define M4
import Vector::*;
import FIFO::*;

interface SymVecLoopReadyBSVIfc#(numeric type n);
   method Action put(Bit#(8) x);
`ifdef M1
   method Vector#(n, Bit#(8)) peekAll();
`endif
`ifdef M2
   method Bit#(8) sumFirst(Vector#(n, Bit#(8)) v);
`endif
`ifdef M3
   method Bit#(8) fold1First(Vector#(n, Bit#(8)) v);
`endif
`ifdef M4
   method Vector#(n, Bit#(8)) condFirst();
`endif
endinterface

`ifndef NOSYNTH
(* synthesize *)
`endif
module mkSymVecLoopReadyBSV(SymVecLoopReadyBSVIfc#(n)) provisos (Add#(1, _n, n));
   FIFO#(Bit#(8)) f <- mkFIFO;
   Reg#(Vector#(n, Bit#(8))) rv <- mkReg(replicate(1));
   function Bit#(8) addF(Integer i) = rv[i] + f.first;
   function Bit#(8) accF(Bit#(8) acc, Bit#(8) x) = acc + x + f.first;
   function Bit#(8) condF(Integer i) = (i == 1) ? f.first : fromInteger(i);
   method Action put(Bit#(8) x) = f.enq(x);
`ifdef M1
   method Vector#(n, Bit#(8)) peekAll() = genWith(addF);
`endif
`ifdef M2
   method Bit#(8) sumFirst(Vector#(n, Bit#(8)) v) = foldl(accF, 0, v);
`endif
`ifdef M3
   method Bit#(8) fold1First(Vector#(n, Bit#(8)) v) = foldl1(accF, v);
`endif
`ifdef M4
   method Vector#(n, Bit#(8)) condFirst() = genWith(condF);
`endif
endmodule

(* synthesize *)
module sysSymVecLoopReadyBSV();
   SymVecLoopReadyBSVIfc#(1) q1 <- mkSymVecLoopReadyBSV;
   SymVecLoopReadyBSVIfc#(3) q3 <- mkSymVecLoopReadyBSV;
   Reg#(Bit#(4)) c <- mkReg(0);
   Vector#(1, Bit#(8)) v1 = cons(5, nil);
   Vector#(3, Bit#(8)) v3 = cons(5, cons(3, cons(1, nil)));
   rule tick; c <= c + 1; if (c == 5) $finish(0); endrule
   rule doPut (c == 2); q1.put(8'h10); q3.put(8'h20); endrule
`ifdef M1
   rule p1 (c < 5); $display("c=%0d n=1 peekAll=%h", c, pack(q1.peekAll)); endrule
   rule p3 (c < 5); $display("c=%0d n=3 peekAll=%h", c, pack(q3.peekAll)); endrule
`endif
`ifdef M2
   rule s1 (c < 5); $display("c=%0d n=1 sumFirst=%h", c, q1.sumFirst(v1)); endrule
   rule s3 (c < 5); $display("c=%0d n=3 sumFirst=%h", c, q3.sumFirst(v3)); endrule
`endif
`ifdef M3
   rule g1 (c < 5); $display("c=%0d n=1 fold1First=%h", c, q1.fold1First(v1)); endrule
   rule g3 (c < 5); $display("c=%0d n=3 fold1First=%h", c, q3.fold1First(v3)); endrule
`endif
`ifdef M4
   rule k1 (c < 5); $display("c=%0d n=1 condFirst=%h", c, pack(q1.condFirst)); endrule
   rule k3 (c < 5); $display("c=%0d n=3 condFirst=%h", c, pack(q3.condFirst)); endrule
`endif
endmodule
