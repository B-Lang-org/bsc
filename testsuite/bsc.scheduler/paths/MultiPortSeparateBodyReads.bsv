// MultiPortSharedBodyLoop without the mutually_exclusive attribute.  r1 and
// r2 can fire together, so the scheduler gives each read a port of its own
// and there is no argument mux.  The path analysis runs before the
// schedule is known and assumes that two reads in rule bodies share a port,
// so it reports an urgency cycle that does not exist.  This design should
// compile.

import MultiPortLookup::*;

(* synthesize *)
module sysMultiPortSeparateBodyReads ();
   Lookup s <- mkLookup;
   Reg#(Bool) flag1 <- mkReg(False);
   Reg#(Bool) flag2 <- mkReg(False);
   Wire#(Bit#(8)) w <- mkDWire(0);
   Reg#(Bit#(8)) x <- mkReg(0);
   Reg#(Bit#(8)) y <- mkReg(0);

   (* descending_urgency = "r3, r1" *)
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
