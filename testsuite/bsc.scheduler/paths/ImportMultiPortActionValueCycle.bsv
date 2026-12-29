// An imported ActionValue method that is declared with two ports and with a
// combinational path from its argument to its result.  The path of a method
// with an enable is not tracked per call, so a loop from the result back to
// the argument is still a cycle.  This must be rejected with G0032.

interface ImportMultiPortAV;
   method ActionValue#(Bit#(4)) av(Bit#(4) a);
endinterface

import "BVI" ImportMultiPortAVMod =
module mkImportMultiPortAV(ImportMultiPortAV);
   default_clock clk(CLK, (*unused*)CLK_GATE);
   default_reset no_reset;
   method OUT av[2](IN) enable(EN);
   schedule av CF av;
   path(IN, OUT);
endmodule

(* synthesize *)
module sysImportMultiPortActionValueCycle(Empty);
   ImportMultiPortAV m <- mkImportMultiPortAV;
   Wire#(Bit#(4)) w <- mkDWire(0);
   Wire#(Bit#(4)) v <- mkDWire(0);

   rule ra;
      let x <- m.av(v);
      w <= x;
   endrule

   rule rb;
      v <= w;
   endrule
endmodule
