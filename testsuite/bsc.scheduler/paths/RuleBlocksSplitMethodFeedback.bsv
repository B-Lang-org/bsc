import FIFOF::*;

// One branch of the split method conflicts with the more urgent rule r;
// the other branch sets a wire that the condition of r reads.  The RDY
// of the method then depends on its own enable: EN_m -> w -> WILL_FIRE_r
// -> RDY_m.  The module itself has no loop, and the path must be
// reported so that a caller can be checked.
interface FeedbackIfc;
   method Action m();
endinterface

(* synthesize *)
(* descending_urgency = "r, m" *)
module mkRuleBlocksSplitMethodFeedback #(Bool ext) (FeedbackIfc);
   Reg#(Bool) sel <- mkReg(False);
   FIFOF#(Bit#(8)) f <- mkUGFIFOF;
   RWire#(Bit#(1)) w <- mkRWire;

   rule r (ext || isValid(w.wget));
      f.enq(1);
   endrule

   method Action m();
      (* split *)
      if (sel)
         f.enq(2);
      else
         w.wset(1);
   endmethod
endmodule
