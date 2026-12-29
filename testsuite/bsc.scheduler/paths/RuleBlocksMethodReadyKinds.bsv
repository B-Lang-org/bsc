import FIFO::*;

// A rule that is more urgent than a method and conflicts with it puts
// its WILL_FIRE into the RDY of the method (see
// RuleBlocksMethodReadyPath.bsv).  These modules cover the other kinds
// of method.  In each of them EN_put reaches the WILL_FIRE of rule r1.

// A value method that the rule blocks: vm reads a wire that am writes,
// so r1 (which calls am) conflicts with val (which calls vm).
interface ValSubIfc;
   method Action am();
   method Bit#(8) vm();
endinterface

(* synthesize *)
module mkRuleBlocksValueSub (ValSubIfc);
   Reg#(Bit#(8)) r <- mkReg(0);
   PulseWire pw <- mkPulseWire;
   method Action am();
      r <= r + 1;
      pw.send;
   endmethod
   method Bit#(8) vm();
      return pw ? r : 0;
   endmethod
endmodule

interface ValIfc;
   method Action put();
   method Bit#(8) val();
endinterface

(* synthesize *)
(* descending_urgency = "r1, val" *)
module mkRuleBlocksValueMethod (ValIfc);
   RWire#(Bit#(1)) rw <- mkRWire;
   ValSubIfc s <- mkRuleBlocksValueSub;

   rule r1 (isValid(rw.wget));
      s.am;
   endrule

   method Action put();
      rw.wset(1);
   endmethod

   method Bit#(8) val();
      return s.vm;
   endmethod
endmodule

// An ActionValue method
interface AVIfc;
   method Action put();
   method ActionValue#(Bit#(8)) get();
endinterface

(* synthesize *)
(* descending_urgency = "r1, get" *)
module mkRuleBlocksActionValue (AVIfc);
   RWire#(Bit#(1)) rw <- mkRWire;
   FIFO#(Bit#(8)) f <- mkFIFO;
   Reg#(Bit#(8)) c <- mkReg(0);

   rule r1 (isValid(rw.wget));
      f.enq(1);
   endrule

   method Action put();
      rw.wset(1);
   endmethod

   method ActionValue#(Bit#(8)) get();
      f.enq(2);
      return c;
   endmethod
endmodule

// A ready port with a name given by the "ready" attribute
interface RenamedIfc;
   method Action put();
   (* ready = "act_ok" *)
   method Action act();
endinterface

(* synthesize *)
(* descending_urgency = "r1, act" *)
module mkRuleBlocksRenamedReady (RenamedIfc);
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

// A method of a sub-interface
interface InnerIfc;
   method Action act();
endinterface

interface OuterIfc;
   method Action put();
   interface InnerIfc sub;
endinterface

(* synthesize *)
(* descending_urgency = "r1, sub_act" *)
module mkRuleBlocksSubIfcMethod (OuterIfc);
   RWire#(Bit#(1)) rw <- mkRWire;
   FIFO#(Bit#(8)) f <- mkFIFO;

   rule r1 (isValid(rw.wget));
      f.enq(1);
   endrule

   method Action put();
      rw.wset(1);
   endmethod

   interface InnerIfc sub;
      method Action act();
         f.enq(2);
      endmethod
   endinterface
endmodule

// Two methods that conflict with each other (both write c).  The rule
// blocks a1 only.  A conflict between two methods is left to the caller
// and adds nothing to a RDY.
interface TwoIfc;
   method Action put();
   method Action a1();
   method Action a2();
endinterface

(* synthesize *)
(* descending_urgency = "r1, a1, a2" *)
module mkRuleBlocksOneOfTwoMethods (TwoIfc);
   RWire#(Bit#(1)) rw <- mkRWire;
   FIFO#(Bit#(8)) f <- mkFIFO;
   Reg#(Bit#(8)) c <- mkReg(0);

   rule r1 (isValid(rw.wget));
      f.enq(1);
   endrule

   method Action put();
      rw.wset(1);
   endmethod

   method Action a1();
      f.enq(2);
      c <= c + 1;
   endmethod

   method Action a2();
      c <= c + 2;
   endmethod
endmodule
