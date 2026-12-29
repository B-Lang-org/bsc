// r1 reads a two-ported method in its predicate.  r2 and r3 are mutually
// exclusive and read other entries in their bodies.  The read of r1 has a
// port of its own; the reads of r2 and r3 share the other port through an
// argument mux.  The mux does not reach the predicate of r1, so r1 can be
// the most urgent rule, as the attribute asks.

import MultiPortLookup::*;

(* synthesize *)
module sysMultiPortPredSharedBody ();
   Lookup s <- mkLookup;
   Reg#(Bit#(4)) a1 <- mkReg(0);
   Reg#(Bit#(4)) a2 <- mkReg(1);
   Reg#(Bit#(4)) a3 <- mkReg(2);
   Reg#(Bit#(2)) sel <- mkReg(0);
   Reg#(Bit#(8)) y <- mkReg(0);

   (* descending_urgency = "r1, r2, r3" *)
   rule r1 (s.f(a1) == 0);
      y <= y + 1;
   endrule

   rule r2 (sel == 1);
      y <= y + s.f(a2);
   endrule

   rule r3 (sel == 2);
      y <= y + s.f(a3);
   endrule
endmodule
