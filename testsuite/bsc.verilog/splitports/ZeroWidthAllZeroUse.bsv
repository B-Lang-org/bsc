// Regression test verifying that an all-zero-width split result is still
// evaluated when its fields are used: the caller keeps the implicit
// condition of the value method that returns it.

import SplitPorts::*;

typedef struct {
   Bit#(0) z1;
   Bit#(0) z2;
} AllZeroStruct deriving (Bits, Eq);

(* noinline *)
function ShallowSplit#(AllZeroStruct) fnAllZeroRes(Bit#(8) x);
   return tagged ShallowSplit (AllZeroStruct { z1: 0, z2: 0 });
endfunction

interface AllZeroUseIfc;
   method ShallowSplit#(AllZeroStruct) getAllZero;
endinterface

(* synthesize *)
module mkZeroWidthAllZeroUseSub(AllZeroUseIfc);
   Reg#(Bit#(3)) c <- mkReg(0);

   rule count;
      c <= c + 1;
   endrule

   // ready in cycles 4 to 7 only
   method ShallowSplit#(AllZeroStruct) getAllZero if (c >= 4);
      return tagged ShallowSplit (AllZeroStruct { z1: 0, z2: 0 });
   endmethod
endmodule

(* synthesize *)
module sysZeroWidthAllZeroUse();
   AllZeroUseIfc sub <- mkZeroWidthAllZeroUseSub;
   Reg#(Bit#(4)) cyc <- mkReg(0);
   Reg#(Bit#(8)) n <- mkReg(0);

   rule tick;
      cyc <= cyc + 1;
      if (cyc == 9) $finish(0);
   endrule

   rule use_all_zero;
      AllZeroStruct az = unShallowSplit(sub.getAllZero);
      AllZeroStruct fz = unShallowSplit(fnAllZeroRes(n));
      $display("use %0d: z1=%0d z2=%0d f1=%0d f2=%0d", n, az.z1, az.z2, fz.z1, fz.z2);
      n <= n + 1;
   endrule
endmodule
