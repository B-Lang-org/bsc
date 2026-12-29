// An action method that reads a two-ported method in its guard and reads
// another entry in its body.  The read in the guard has a port of its own,
// so there is no path from the enable of the method to its ready signal.

import MultiPortLookup::*;

interface StepIfc;
   method Action step();
endinterface

(* synthesize *)
module mkMultiPortActionMethodGuard_Sub (StepIfc);
   Lookup s <- mkLookup;
   Reg#(Bit#(4)) a2 <- mkReg(1);
   Reg#(Bit#(8)) y <- mkReg(0);

   method Action step() if (s.f(0) == 0);
      y <= s.f(a2) + 1;
   endmethod
endmodule

(* synthesize *)
module sysMultiPortActionMethodGuard ();
   StepIfc sub <- mkMultiPortActionMethodGuard_Sub;

   rule r1;
      sub.step();
   endrule
endmodule
