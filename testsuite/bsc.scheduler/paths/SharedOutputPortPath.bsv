// An imported module in which two value methods share one output port.
// A path that is declared to that port reaches both methods.
interface SharedOutIfc;
   method Bool a();
   method Bool b();
   method Action c(Bool x);
endinterface

import "BVI" SharedOut =
module mkSharedOut(SharedOutIfc);
   default_clock clk(CLK, (*unused*)CLK_GATE);
   no_reset;
   method OUT a();
   method OUT b();
   method c(IN_C) enable(EN_C);
   schedule (a, b) CF (a, b, c);
   schedule c C c;
   path(IN_C, OUT);
endmodule

(* synthesize *)
module sysSharedOutputPortPath();
   SharedOutIfc s <- mkSharedOut;
   rule r;
      s.c(s.a && s.b);
   endrule
endmodule
