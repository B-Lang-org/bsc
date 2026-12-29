import FIFO::*;

// A split method has one rule for each branch.  Rule r1 is more urgent
// than the method and conflicts with the branch that enqueues into f1,
// so EN_put (which reaches the WILL_FIRE of r1) has a path into RDY_act.
// It has no path into status: r1 only blocks the RDY output, and the
// other branch, which drives status, depends on EN_act alone.
interface SplitIfc;
   method Action put();
   method Action act(Bit#(8) x);
   method Bit#(8) status();
endinterface

(* synthesize *)
(* descending_urgency = "r1, act" *)
module mkRuleBlocksSplitMethod (SplitIfc);
   RWire#(Bit#(1)) rw_in <- mkRWire;
   RWire#(Bit#(8)) rw_out <- mkRWire;
   FIFO#(Bit#(8)) f1 <- mkFIFO;
   FIFO#(Bit#(8)) f2 <- mkFIFO;
   Reg#(Bool) b <- mkReg(False);

   rule r1 (isValid(rw_in.wget));
      f1.enq(1);
   endrule

   method Action put();
      rw_in.wset(1);
   endmethod

   method Action act(Bit#(8) x);
      (* split *)
      if (b)
         f1.enq(x);
      else begin
         f2.enq(x);
         rw_out.wset(x);
      end
   endmethod

   method Bit#(8) status();
      return fromMaybe(0, rw_out.wget);
   endmethod
endmodule

// This parent never calls act, so its rule, which reads status and calls
// put, does not depend on its own firing.
(* synthesize *)
module mkRuleBlocksSplitMethodParent (Empty);
   SplitIfc m <- mkRuleBlocksSplitMethod;

   rule r_put (m.status() == 0);
      m.put();
   endrule
endmodule
