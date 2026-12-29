import FIFO::*;

// When a user rule is more urgent than a method and conflicts with it,
// Esposito wires !WILL_FIRE_rule into RDY_method.  If a module input
// reaches WILL_FIRE_rule (here EN_put -> rw.wset -> rw.whas -> WF_r1),
// VPathInfo must report the resulting path into RDY_act.  The rule does
// not conflict with val (enq and first of a FIFO are conflict-free), so
// there is no path into RDY_val.
interface Ifc;
   method Action put();
   method Action act();
   method Bit#(8) val();
endinterface

(* synthesize *)
(* descending_urgency = "r1, act, val" *)
module mkRuleBlocksMethodReadyPath (Ifc);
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

   method Bit#(8) val();
      return f.first;
   endmethod
endmodule
