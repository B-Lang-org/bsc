// r1 and r2 call a one-ported value method with different arguments, so
// the argument is selected by a WILL_FIRE.  The result of the method is
// split into two ports.  r1 passes the whole result to an action method
// with a split argument; r2 reads one field.  That field reaches the
// predicate of r3, so r1 has to be more urgent than r3; the attribute asks
// for the opposite order.

import SplitPorts::*;
import SplitResultArgMuxSub::*;

(* synthesize *)
module sysSplitResultArgMuxLoop ();
   SubIfc sub <- mkSplitResultArgMuxSub;
   SinkIfc snk <- mkSplitResultArgMuxSink;
   Reg#(Bool) flag1 <- mkReg(False);
   Reg#(Bool) flag2 <- mkReg(False);
   Wire#(Bit#(8)) w <- mkDWire(0);
   Reg#(Bit#(8)) y <- mkReg(0);

   (* descending_urgency = "r3, r1" *)
   (* mutually_exclusive = "r1, r2" *)
   rule r1 (flag1);
      snk.put(sub.op(0));
      y <= y + 2;
   endrule

   rule r2 (flag2);
      w <= unShallowSplit(sub.op(2)).p1;
   endrule

   rule r3 (w == 0);
      y <= y + 1;
   endrule
endmodule
