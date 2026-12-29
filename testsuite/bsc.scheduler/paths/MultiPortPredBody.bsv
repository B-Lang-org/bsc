// A rule that reads a two-ported method in its predicate and reads another
// entry in its body.  The read in the predicate has a port of its own, so
// there is no argument mux and no path from the rule's WILL_FIRE back to
// its CAN_FIRE.

import MultiPortLookup::*;

(* synthesize *)
module sysMultiPortPredBody ();
   Lookup s <- mkLookup;
   Reg#(Bit#(4)) a1 <- mkReg(0);
   Reg#(Bit#(4)) a2 <- mkReg(1);
   Reg#(Bit#(8)) y <- mkReg(0);

   rule r1 (s.f(a1) == 0);
      y <= s.f(a2) + 1;
   endrule
endmodule
