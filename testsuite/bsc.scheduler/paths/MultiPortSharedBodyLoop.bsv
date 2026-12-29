// r1 and r2 are mutually exclusive and read a two-ported method in their
// bodies, so the two reads share a port and the address is selected by a
// WILL_FIRE.  The read of r2 reaches the predicate of r3 through a wire,
// so r1 has to be more urgent than r3.  The attribute asks for the
// opposite order, which is an urgency cycle.

import MultiPortLookup::*;

(* synthesize *)
module sysMultiPortSharedBodyLoop ();
   Lookup s <- mkLookup;
   Reg#(Bool) flag1 <- mkReg(False);
   Reg#(Bool) flag2 <- mkReg(False);
   Wire#(Bit#(8)) w <- mkDWire(0);
   Reg#(Bit#(8)) x <- mkReg(0);
   Reg#(Bit#(8)) y <- mkReg(0);

   (* descending_urgency = "r3, r1" *)
   (* mutually_exclusive = "r1, r2" *)
   rule r1 (flag1);
      x <= s.f(0);
      y <= y + 2;
   endrule

   rule r2 (flag2);
      w <= s.f(1);
   endrule

   rule r3 (w == 0);
      y <= y + 1;
   endrule
endmodule
