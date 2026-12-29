import FIFO::*;

// The path EN_put -> RDY_act of the child closes a loop in the parent:
// rule pa calls act, and rule pb, which calls put, is less urgent than
// pa and conflicts with it.  So EN_put depends on WILL_FIRE_pa, which
// depends on RDY_act, which depends on EN_put.
interface LoopIfc;
   method Action put();
   method Action act();
endinterface

(* synthesize *)
(* descending_urgency = "r1, act" *)
module mkRuleBlocksMethodReadyLoopSub (LoopIfc);
   RWire#(Bit#(1)) rw <- mkRWire;
   FIFO#(Bit#(8)) f <- mkFIFO;

   rule r1 (isValid(rw.wget));
      f.enq(1);
   endrule

   method Action put();
      rw.wset(1);
   endmethod

   method Action act();
      f.enq(2);
   endmethod
endmodule

(* synthesize *)
(* descending_urgency = "pa, pb" *)
module mkRuleBlocksMethodReadyLoop (Empty);
   LoopIfc s <- mkRuleBlocksMethodReadyLoopSub;
   Reg#(Bit#(8)) x <- mkReg(0);

   rule pa;
      s.act();
      x <= x + 1;
   endrule

   rule pb;
      s.put();
      x <= x + 2;
   endrule
endmodule
