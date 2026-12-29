import FIFO::*;

// Compiled with -resource-simple: the two uses of sub.lookup share one
// port, so the argument of av reaches the condition of r1 through the
// shared port, and r1 blocks one branch of av.  The RDY of av then
// depends on the argument and the enable of av, which is not a loop
// inside this module.
interface LookupIfc;
   method Bit#(8) lookup(Bit#(8) a);
endinterface

(* synthesize *)
module mkRuleBlocksSharedPortSub (LookupIfc);
   method Bit#(8) lookup(Bit#(8) a) = a + 1;
endmodule

interface SharedIfc;
   method Action put();
   method ActionValue#(Bit#(8)) av(Bit#(8) x);
endinterface

(* synthesize *)
(* descending_urgency = "r0, r1, av" *)
module mkRuleBlocksSplitMethodSharedPort (SharedIfc);
   LookupIfc sub <- mkRuleBlocksSharedPortSub;
   RWire#(Bit#(1)) rw <- mkRWire;
   RWire#(Bool) rw2 <- mkRWire;
   FIFO#(Bit#(8)) f1 <- mkFIFO;
   FIFO#(Bit#(8)) f2 <- mkFIFO;
   Reg#(Bool) b <- mkReg(False);

   rule r0;
      rw2.wset(sub.lookup(0) == 0);
   endrule

   rule r1 (isValid(rw.wget) && fromMaybe(False, rw2.wget));
      f1.enq(1);
   endrule

   method Action put();
      rw.wset(1);
   endmethod

   method ActionValue#(Bit#(8)) av(Bit#(8) x);
      (* split *)
      if (b)
         f1.enq(x);
      else
         f2.enq(x + 1);
      return sub.lookup(x);
   endmethod
endmodule
