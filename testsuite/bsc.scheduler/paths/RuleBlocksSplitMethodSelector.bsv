// A rule blocks one rule of a split method.  The ready signal of the method
// then depends on the condition that selects the rule: here the enable of
// another method, and a port of the module.

import FIFOF::*;
interface SelectorIfc;
   method Action setsel();
   method Action m();
endinterface

(* synthesize *)
(* descending_urgency = "r, m" *)
module mkRuleBlocksSplitMethodSelector(SelectorIfc);
   PulseWire selw <- mkPulseWire;
   FIFOF#(Bit#(8)) f <- mkUGFIFOF;
   Reg#(Bit#(8)) g <- mkReg(0);
   Reg#(Bool) go <- mkReg(True);

   rule r (go);
      f.enq(1);
   endrule

   method Action setsel();
      selw.send;
   endmethod

   method Action m();
      (* split *)
      if (selw)
         f.enq(2);
      else
         g <= 5;
   endmethod
endmodule

interface SelectorPortIfc;
   method Action m();
endinterface

(* synthesize *)
(* descending_urgency = "r, m" *)
module mkRuleBlocksSplitMethodSelectorPort#(Bool selp)(SelectorPortIfc);
   FIFOF#(Bit#(8)) f <- mkUGFIFOF;
   Reg#(Bit#(8)) g <- mkReg(0);
   Reg#(Bool) go <- mkReg(True);

   rule r (go);
      f.enq(1);
   endrule

   method Action m();
      (* split *)
      if (selp)
         f.enq(2);
      else
         g <= 5;
   endmethod
endmodule
