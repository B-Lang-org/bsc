// A call of a two-ported method in an instantiation argument has a port
// of its own, like a call in a predicate.  The rule reads the submodule
// that gets the argument in its predicate and reads another entry in its
// body.  There is no argument mux and no path from the rule's WILL_FIRE
// back to its CAN_FIRE.

import MultiPortLookup::*;

interface GetIfc;
   method Bit#(8) get();
endinterface

(* synthesize *)
module mkMultiPortInstArg_Sub #(Bit#(8) v) (GetIfc);
   method Bit#(8) get() = v;
endmodule

(* synthesize *)
module sysMultiPortInstArg ();
   Lookup s <- mkLookup;
   Reg#(Bit#(4)) a2 <- mkReg(1);
   Reg#(Bit#(8)) y <- mkReg(0);
   GetIfc sub <- mkMultiPortInstArg_Sub(s.f(0));

   rule r1 (sub.get() == 0);
      y <= s.f(a2) + 1;
   endrule
endmodule
