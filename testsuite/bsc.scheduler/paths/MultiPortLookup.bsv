// A lookup with two read ports and a combinational path from each address
// to its data output.  Used by the MultiPort* tests of the path analysis.

interface Lookup;
   method Bit#(8) f(Bit#(4) addr);
endinterface

import "BVI" LookupMem =
module mkLookup (Lookup);
   default_clock clk(CLK, (*unused*) CLK_GATE);
   default_reset no_reset;
   method D_OUT f[2](ADDR);
   schedule f CF f;
   path(ADDR, D_OUT);
endmodule
