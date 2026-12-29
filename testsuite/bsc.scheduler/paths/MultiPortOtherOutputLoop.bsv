// A two-ported lookup with a second output that depends on the address.
// r1 and r2 are mutually exclusive, so their reads share a port and the
// address is selected by a WILL_FIRE.  The second output reaches the
// predicate of r3, so r1 has to be more urgent than r3.  The attribute
// asks for the opposite order, which is an urgency cycle.

interface LookupHit;
   method Bit#(8) f(Bit#(4) addr);
   method Bool hit();
endinterface

import "BVI" LookupHitMem =
module mkLookupHit (LookupHit);
   default_clock clk(CLK, (*unused*) CLK_GATE);
   default_reset no_reset;
   method D_OUT f[2](ADDR);
   method HIT hit();
   schedule (f, hit) CF (f, hit);
   path(ADDR, D_OUT);
   path(ADDR, HIT);
endmodule

(* synthesize *)
module sysMultiPortOtherOutputLoop ();
   LookupHit s <- mkLookupHit;
   Reg#(Bool) flag1 <- mkReg(False);
   Reg#(Bool) flag2 <- mkReg(False);
   Reg#(Bit#(8)) x <- mkReg(0);
   Reg#(Bit#(8)) y <- mkReg(0);

   (* descending_urgency = "r3, r1" *)
   (* mutually_exclusive = "r1, r2" *)
   rule r1 (flag1);
      x <= s.f(0);
      y <= y + 2;
   endrule

   rule r2 (flag2);
      x <= s.f(1);
   endrule

   rule r3 (s.hit());
      y <= y + 1;
   endrule
endmodule
