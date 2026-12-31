// SymVecFoldInitBSV: register reset values computed by folds whose step ignores the
// accumulator (both back ends must take the last chain value).
//
// The module under test has a numeric size parameter and is synthesized.
// The expected output is the output of this source compiled with
// -D NOSYNTH, which elaborates the module at each fixed size instead.
import Vector::*;

interface SymVecFoldInitBSVIfc#(numeric type n);
   method Bit#(8) g1();
   method Bit#(8) g2();
   method Vector#(n, Bit#(8)) g3();
   method Bit#(8) g4();
   method Bit#(8) g5();
endinterface

`ifndef NOSYNTH
(* synthesize *)
`endif
module mkSymVecFoldInitBSV(SymVecFoldInitBSVIfc#(n)) provisos (Add#(1, _n, n));
   function Bit#(8) snd(Bit#(8) acc, Bit#(8) x) = x;
   function Bit#(8) add(Bit#(8) acc, Bit#(8) x) = acc + x;
   function Bit#(8) fstR(Bit#(8) x, Bit#(8) acc) = x;
   function Bit#(8) times3(Integer i) = fromInteger(i) * 3 + 1;
   function Bit#(8) mx(Bit#(8) a, Bit#(8) b) = (a > b) ? a : b;
   Vector#(n, Bit#(8)) iv = genWith(times3);
   Reg#(Bit#(8)) r1 <- mkReg(foldl(snd, 0, iv));
   Reg#(Bit#(8)) r2 <- mkReg(foldl(add, 0, iv));
   Reg#(Vector#(n, Bit#(8))) r3 <- mkReg(iv);
   Reg#(Bit#(8)) r4 <- mkReg(foldr(fstR, 0, iv));
   Reg#(Bit#(8)) r5 <- mkReg(foldl1(mx, iv));
   method Bit#(8) g1() = r1;
   method Bit#(8) g2() = r2;
   method Vector#(n, Bit#(8)) g3() = r3;
   method Bit#(8) g4() = r4;
   method Bit#(8) g5() = r5;
endmodule

(* synthesize *)
module sysSymVecFoldInitBSV();
   SymVecFoldInitBSVIfc#(1) q1 <- mkSymVecFoldInitBSV;
   SymVecFoldInitBSVIfc#(4) q4 <- mkSymVecFoldInitBSV;
   rule r;
      $display("n=1 r1=%0d r2=%0d r3=%h r4=%0d r5=%0d", q1.g1, q1.g2, pack(q1.g3), q1.g4, q1.g5);
      $display("n=4 r1=%0d r2=%0d r3=%h r4=%0d r5=%0d", q4.g1, q4.g2, pack(q4.g3), q4.g4, q4.g5);
      $finish(0);
   endrule
endmodule
