// G0006: m is always_ready, but the more urgent rule r conflicts with it, so
// m cannot execute in a cycle where r fires.

interface Ifc;
   method Action m;
   method Bit#(8) cur;
endinterface

(* synthesize, always_ready *)
module sysAlwaysReadyBlockedAction(Ifc);
   Reg#(Bit#(8)) x <- mkReg(0);

   (* descending_urgency = "r, m" *)
   rule r (x[0] == 1);
      x <= x + 1;
   endrule

   method Action m;
      x <= x + 2;
   endmethod

   method cur = x;
endmodule
