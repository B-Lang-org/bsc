// Regression test for -ddumpLambdaCalculus and -ddumpSAL with void method
// arguments and single-non-zero-field ShallowSplit results (value, used
// ActionValue, and unused ActionValue).

import SplitPorts::*;

typedef struct {
   Bit#(0) tag;
   Bit#(4) d;
} Res deriving (Bits, Eq);

interface VoidAndZeroSplitIfc;
   method Action poke(void v);
   method ShallowSplit#(Res) get;
   method ActionValue#(ShallowSplit#(Res)) take;
   method ActionValue#(ShallowSplit#(Res)) takeUnused;
endinterface

(* synthesize *)
module mkVoidAndZeroSplitLeaf(VoidAndZeroSplitIfc);
   Reg#(Bit#(4)) c <- mkReg(0);

   method Action poke(void v);
      c <= c + 1;
   endmethod

   method ShallowSplit#(Res) get =
      tagged ShallowSplit (Res { tag: 0, d: c });

   method ActionValue#(ShallowSplit#(Res)) take;
      c <= c + 1;
      return tagged ShallowSplit (Res { tag: 0, d: c });
   endmethod

   method ActionValue#(ShallowSplit#(Res)) takeUnused;
      c <= c + 2;
      return tagged ShallowSplit (Res { tag: 0, d: c });
   endmethod
endmodule

(* synthesize *)
module sysVoidAndZeroSplit();
   VoidAndZeroSplitIfc leaf <- mkVoidAndZeroSplitLeaf;
   Reg#(Bit#(4)) r <- mkReg(0);
   Reg#(Bit#(2)) s <- mkReg(0);

   rule r0 (s == 0);
      leaf.poke(?);
      s <= 1;
   endrule

   rule r1 (s == 1);
      let g  = unShallowSplit(leaf.get);
      let t <- leaf.take;
      r <= g.d + unShallowSplit(t).d;
      s <= 2;
   endrule

   rule r2 (s == 2);
      let _u <- leaf.takeUnused;
      s <= 0;
   endrule
endmodule
