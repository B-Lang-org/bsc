// SymVecDeepSeqBSV: implicit conditions of the elements of a symbolic-length Vector are
// seen by deep sequencing and by impCondOf.
//
// The module under test has a numeric size parameter and is synthesized.
// The expected output is the output of this source compiled with
// -D NOSYNTH, which elaborates the module at each fixed size instead.
`define DEEP
`define IMP
import Vector::*;
import FIFO::*;

interface SymVecDeepSeqBSVIfc#(numeric type n);
   method Action put(Bit#(8) x);
`ifdef DEEP
   method Bit#(8) mDeep();
`endif
`ifdef IMP
   method Bool mImp();
`endif
endinterface

`ifndef NOSYNTH
(* synthesize *)
`endif
module mkSymVecDeepSeqBSV(SymVecDeepSeqBSVIfc#(n)) provisos (Add#(1, _n, n));
   FIFO#(Bit#(8)) f <- mkFIFO;
   function Bit#(8) g(Integer i) = f.first + fromInteger(i);
   Vector#(n, Bit#(8)) v = genWith(g);
   method Action put(Bit#(8) x) = f.enq(x);
`ifdef DEEP
   method Bit#(8) mDeep() = primDeepSeqCond(v, 8'h42);
`endif
`ifdef IMP
   method Bool mImp() = impCondOf(v);
`endif
endmodule

(* synthesize *)
module sysSymVecDeepSeqBSV();
   SymVecDeepSeqBSVIfc#(3) d <- mkSymVecDeepSeqBSV;
   Reg#(Bit#(4)) c <- mkReg(0);
   rule cnt; c <= c + 1; if (c == 5) $finish(0); endrule
   rule doPut (c == 2); d.put(8'h10); endrule
`ifdef DEEP
   rule showD; $display("c=%0d mDeep=%h", c, d.mDeep); endrule
`endif
`ifdef IMP
   rule showI; $display("c=%0d mImp=%b", c, d.mImp); endrule
`endif
endmodule
