// SymVecLoopFactBSV: a size comparison that is first evaluated inside a loop body keeps its
// value for the uses outside the loop.
//
// The module under test has a numeric size parameter and is synthesized.
// The expected output is the output of this source compiled with
// -D NOSYNTH, which elaborates the module at each fixed size instead.
import Vector::*;

interface SymVecLoopFactBSVIfc#(numeric type n);
   method Bit#(8) loopFirst(Vector#(n, Bit#(8)) v);
   method Bit#(8) outsideFirst(Vector#(n, Bit#(8)) v);
   method Bit#(8) outsideOnly(Vector#(n, Bit#(8)) v);
endinterface

`ifndef NOSYNTH
(* synthesize *)
`endif
module mkSymVecLoopFactBSV(SymVecLoopFactBSVIfc#(n)) provisos (Add#(1, _n, n));
   method Bit#(8) loopFirst(Vector#(n, Bit#(8)) v);
      Bool big = valueOf(n) >= 2;
      function Bit#(8) f(Bit#(8) a, Bit#(8) b) = big ? (a + b) : (a - b);
      Bit#(8) s = foldl1(f, v);
      return s + (big ? 8'h40 : 8'h00);
   endmethod
   method Bit#(8) outsideFirst(Vector#(n, Bit#(8)) v);
      Bool big = valueOf(n) >= 2;
      function Bit#(8) f(Bit#(8) a, Bit#(8) b) = big ? (a + b) : (a - b);
      Bit#(8) s = foldl1(f, v);
      return (big ? 8'h40 : 8'h00) + s;
   endmethod
   method Bit#(8) outsideOnly(Vector#(n, Bit#(8)) v);
      Bool big = valueOf(n) >= 2;
      function Bit#(8) f(Bit#(8) a, Bit#(8) b) = a + b;
      Bit#(8) s = foldl1(f, v);
      return s + (big ? 8'h40 : 8'h00);
   endmethod
endmodule

(* synthesize *)
module sysSymVecLoopFactBSV();
   SymVecLoopFactBSVIfc#(1) q1 <- mkSymVecLoopFactBSV;
   SymVecLoopFactBSVIfc#(2) q2 <- mkSymVecLoopFactBSV;
   SymVecLoopFactBSVIfc#(3) q3 <- mkSymVecLoopFactBSV;
   Vector#(1, Bit#(8)) v1 = cons(5, nil);
   Vector#(2, Bit#(8)) v2 = cons(5, cons(3, nil));
   Vector#(3, Bit#(8)) v3 = cons(5, cons(3, cons(1, nil)));
   rule r;
      $display("n=1 loopFirst=%02h outsideFirst=%02h outsideOnly=%02h", q1.loopFirst(v1), q1.outsideFirst(v1), q1.outsideOnly(v1));
      $display("n=2 loopFirst=%02h outsideFirst=%02h outsideOnly=%02h", q2.loopFirst(v2), q2.outsideFirst(v2), q2.outsideOnly(v2));
      $display("n=3 loopFirst=%02h outsideFirst=%02h outsideOnly=%02h", q3.loopFirst(v3), q3.outsideFirst(v3), q3.outsideOnly(v3));
      $finish(0);
   endrule
endmodule
