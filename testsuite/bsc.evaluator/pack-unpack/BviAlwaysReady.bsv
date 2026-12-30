package BviAlwaysReady;

// An import-BVI method without a ready port is always ready, and stays
// provably so through the coercion in the desugaring: the wrapper's
// always_ready obligation holds.
import "BVI" NoRdy =
   module mkNoRdy(NoRdyIfc);
      default_clock clk(CLK);
      default_reset no_reset;
      method OUT out();
      schedule out CF out;
   endmodule

interface NoRdyIfc;
   method Bit#(8) out();
endinterface

(* synthesize, always_ready *)
module mkBviAlwaysReady(NoRdyIfc);
   NoRdyIfc dut <- mkNoRdy;
   method out = dut.out;
endmodule

endpackage
