package StateLoopLong;

// ITransform pushes a negation, or a comparison with a constant, into the
// branches of a conditional.  In these loops the branches are shared by
// later steps, so the push has to share its results.  Done once per path,
// it takes time exponential in the number of steps.

import StateLoop :: *;
import Vector :: *;

typedef 32 Steps;

(* noinline *)
function Bit#(Steps) bitEqLong(Bit#(Steps) bs) = bitEq(bs);

(* noinline *)
function Bit#(Steps) bitLessLong(Bit#(Steps) bs) = bitLess(bs);

(* noinline *)
function Bit#(Steps) bitSignedLong(Bit#(Steps) bs) = bitSigned(bs);

(* noinline *)
function Bit#(Steps) wideEqLong(Bit#(Steps) bs) = wideEq(bs);

(* noinline *)
function Bit#(Steps) wideLessLong(Bit#(Steps) bs) = wideLess(bs);

(* noinline *)
function Bit#(Steps) wideSignedLong(Bit#(Steps) bs) = wideSigned(bs);

(* noinline *)
function Bit#(Steps) wideLessEqualLong(Bit#(Steps) bs) = wideLessEqual(bs);

(* noinline *)
function Bit#(Steps) wideSignedLessLong(Bit#(Steps) bs) = wideSignedLess(bs);

(* noinline *)
function Bit#(Steps) enumEqLong(Bit#(Steps) bs) = enumEq(bs);

// 1024 numbers, shifted so that each bit is the lowest one set for some
(* synthesize *)
module sysStateLoopLong();
   Reg#(Bit#(11)) count <- mkReg(0);
   Reg#(Bit#(Steps)) seed <- mkReg(1);
   Bit#(5) shift = truncate(count);
   Bit#(Steps) x = seed << shift;
   Bit#(Steps) lowest = x & (~x + 1);

   Vector#(9, Bit#(Steps)) rs = newVector;
   rs[0] = bitEqLong(x);
   rs[1] = bitLessLong(x);
   rs[2] = bitSignedLong(x);
   rs[3] = wideEqLong(x);
   rs[4] = wideLessLong(x);
   rs[5] = wideSignedLong(x);
   rs[6] = wideLessEqualLong(x);
   rs[7] = wideSignedLessLong(x);
   rs[8] = enumEqLong(x);

   rule check (msb(count) == 0);
      for (Integer i = 0; i < 9; i = i + 1)
         if (rs[i] != lowest)
            $display("loop %0d, input %b: %b", i, x, rs[i]);
      seed <= seed * 1664525 + 1013904223;
      count <= count + 1;
   endrule

   rule done (msb(count) == 1);
      $display("checked %0d inputs", count);
      $finish(0);
   endrule
endmodule

endpackage
