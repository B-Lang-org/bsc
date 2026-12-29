// Two conflicting rules.  r1 reads a two-ported method in its predicate
// and r2 reads another entry in its body.  Each read has a port of its
// own, so the firing of r2 does not reach the predicate of r1 and the
// compiler is free to make r1 the more urgent rule (with a warning).

import MultiPortLookup::*;

(* synthesize *)
module sysMultiPortPredUrgency ();
   Lookup s <- mkLookup;
   Reg#(Bool) flag <- mkReg(False);
   Reg#(Bit#(8)) y <- mkReg(0);

   rule r1 (s.f(0) == 0);
      y <= y + 1;
   endrule

   rule r2 (flag);
      y <= y + s.f(1);
   endrule
endmodule
