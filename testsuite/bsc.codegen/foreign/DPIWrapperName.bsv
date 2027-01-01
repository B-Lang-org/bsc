// The C wrapper of a polymorphic import has the name of another C function.

import "BDPI" function Action poke(Bit#(n) v);
import "BDPI" function Action poke__w8_bs_dpi_wrapper(Bit#(32) v);

(* synthesize *)
module mkDPIWrapperName(Empty);
   Reg#(Bit#(8)) a <- mkReg(1);

   rule r;
      poke(a);
      poke__w8_bs_dpi_wrapper(5);
   endrule
endmodule
