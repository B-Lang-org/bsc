// A polymorphic function whose result one call uses at zero width.
// Such a result has no SystemVerilog form, but the C function still
// takes a pointer for it.

import "BDPI" function ActionValue#(Bit#(n)) poly_action(Bit#(n) x, Bit#(32) n);

(* synthesize *)
module sysDPIPolyZeroResult ();
   Reg#(Bit#(12)) r <- mkReg(1);

   rule step;
      Bit#(12) v <- poly_action(r + 1, 12);
      Bit#(0)  z <- poly_action(0, 0);
      r <= v;
      $display("%0d", v);
      if (r == 3) $finish(0);
   endrule
endmodule
