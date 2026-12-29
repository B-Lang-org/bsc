// r1 reads a two-ported method in its predicate and uses the same read
// in its body, so the body read uses the predicate's port.  r2 and r3 are
// mutually exclusive and share the other port through an argument mux.
// The read of r2 reaches the predicate of r4.  The WILL_FIRE of r1 does
// not select that mux, so r4 can be more urgent than r1, as the attribute
// asks.

import MultiPortLookup::*;

(* synthesize *)
module sysMultiPortOwnPortBody ();
   Lookup s <- mkLookup;
   Reg#(Bit#(4)) a1 <- mkReg(0);
   Reg#(Bit#(4)) a2 <- mkReg(1);
   Reg#(Bit#(4)) a3 <- mkReg(2);
   Reg#(Bit#(2)) sel <- mkReg(0);
   Wire#(Bit#(8)) w <- mkDWire(0);
   Reg#(Bit#(8)) x <- mkReg(0);
   Reg#(Bit#(8)) y <- mkReg(0);

   (* descending_urgency = "r4, r1" *)
   rule r1 (s.f(a1) == 0);
      y <= y + s.f(a1);
   endrule

   rule r2 (sel == 1);
      w <= s.f(a2);
   endrule

   rule r3 (sel == 2);
      x <= s.f(a3);
   endrule

   rule r4 (w == 0);
      y <= y + 1;
   endrule
endmodule
