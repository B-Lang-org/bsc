// SymVecFoldInitCondBSV: a register reset value computed by a fold with a conditional step.
//
// The module under test has a numeric size parameter and is synthesized.
// The expected output is the output of this source compiled with
// -D NOSYNTH, which elaborates the module at each fixed size instead.
import Vector::*;

interface SymVecFoldInitCondBSVIfc#(numeric type n);
   method Bit#(8) g();
   method Bit#(8) h();
endinterface

`ifndef NOSYNTH
(* synthesize *)
`endif
module mkSymVecFoldInitCondBSV(SymVecFoldInitCondBSVIfc#(n)) provisos (Add#(1, _n, n));
   function Bit#(8) times3(Integer i) = fromInteger(i) * 3 + 1;
   function Bool isFour(Bit#(8) x) = (x == 4);
   function Bool isOdd(Bit#(8) x) = (x[0] == 1);
   function Bit#(8) lastIdx(Bit#(8) acc, Integer i) = (i == valueOf(n) - 1) ? fromInteger(i) + 8'h20 : acc;
   function Bit#(8) firstBig(Bit#(8) acc, Bit#(8) x) = (x > 3) ? x : acc;
   Vector#(n, Bit#(8)) iv = genWith(times3);
   Vector#(n, Integer) gi = genVector;
   Reg#(Bool) rAny <- mkReg(any(isFour, iv));
   Reg#(Bool) rElem <- mkReg(elem(7, iv));
   Reg#(Bool) rAll <- mkReg(all(isOdd, iv));
   Reg#(Bit#(8)) rLast <- mkReg(foldl(lastIdx, 0, gi));
   Reg#(Bit#(8)) rBig <- mkReg(foldl(firstBig, 0, iv));
   method Bit#(8) g() = {5'd0, pack(rAny), pack(rElem), pack(rAll)};
   method Bit#(8) h() = rLast + rBig;
endmodule

(* synthesize *)
module sysSymVecFoldInitCondBSV();
   SymVecFoldInitCondBSVIfc#(1) q1 <- mkSymVecFoldInitCondBSV;
   SymVecFoldInitCondBSVIfc#(2) q2 <- mkSymVecFoldInitCondBSV;
   SymVecFoldInitCondBSVIfc#(3) q3 <- mkSymVecFoldInitCondBSV;
   SymVecFoldInitCondBSVIfc#(4) q4 <- mkSymVecFoldInitCondBSV;
   rule r;
      $display("n=1 any/elem/all=%03b h=%02h", q1.g[2:0], q1.h);
      $display("n=2 any/elem/all=%03b h=%02h", q2.g[2:0], q2.h);
      $display("n=3 any/elem/all=%03b h=%02h", q3.g[2:0], q3.h);
      $display("n=4 any/elem/all=%03b h=%02h", q4.g[2:0], q4.h);
      $finish(0);
   endrule
endmodule
