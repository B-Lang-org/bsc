package StateLoopCheck;

// The loops of StateLoop, for every input, at a size with enough paths for
// the push into shared values

import StateLoop :: *;
import Vector :: *;

typedef 12 Steps;

(* noinline *)
function Bit#(Steps) bitEqShort(Bit#(Steps) bs) = bitEq(bs);

(* noinline *)
function Bit#(Steps) bitLessShort(Bit#(Steps) bs) = bitLess(bs);

(* noinline *)
function Bit#(Steps) bitSignedShort(Bit#(Steps) bs) = bitSigned(bs);

(* noinline *)
function Bit#(Steps) wideEqShort(Bit#(Steps) bs) = wideEq(bs);

(* noinline *)
function Bit#(Steps) wideLessShort(Bit#(Steps) bs) = wideLess(bs);

(* noinline *)
function Bit#(Steps) wideSignedShort(Bit#(Steps) bs) = wideSigned(bs);

(* noinline *)
function Bit#(Steps) enumEqShort(Bit#(Steps) bs) = enumEq(bs);

(* noinline *)
function Bit#(Steps) wideLessEqualShort(Bit#(Steps) bs) = wideLessEqual(bs);

(* noinline *)
function Bit#(Steps) wideSignedLessShort(Bit#(Steps) bs) = wideSignedLess(bs);

(* synthesize *)
module sysStateLoopCheck();
   Reg#(Bit#(TAdd#(Steps, 1))) count <- mkReg(0);
   Bit#(Steps) x = truncate(count);
   Bit#(Steps) lowest = x & (~x + 1);

   Vector#(9, Bit#(Steps)) rs = newVector;
   rs[0] = bitEqShort(x);
   rs[1] = bitLessShort(x);
   rs[2] = bitSignedShort(x);
   rs[3] = wideEqShort(x);
   rs[4] = wideLessShort(x);
   rs[5] = wideSignedShort(x);
   rs[6] = enumEqShort(x);
   rs[7] = wideLessEqualShort(x);
   rs[8] = wideSignedLessShort(x);

   rule check (msb(count) == 0);
      for (Integer i = 0; i < 9; i = i + 1)
         if (rs[i] != lowest)
            $display("loop %0d, input %b: %b", i, x, rs[i]);
      count <= count + 1;
   endrule

   rule done (msb(count) == 1);
      $display("checked %0d inputs", count);
      $finish(0);
   endrule
endmodule

endpackage
