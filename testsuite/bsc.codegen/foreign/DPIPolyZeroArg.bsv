// Pure polymorphic functions called with a zero-width input argument
// (both scalar-return expression calls and wide/polymorphic-return calls).
// Such an argument has no SystemVerilog form, so the import omits it and
// the C wrapper supplies zeroed storage for the pointer.

import "BDPI" function Bit#(32) poly_zero_in(Bit#(n) x, Bit#(32) n);
import "BDPI" function Bit#(32) poly_zero_only(Bit#(n) x);
import "BDPI" function Bit#(m) poly_from_zero(Bit#(n) x, Bit#(32) n);

(* synthesize *)
module sysDPIPolyZeroArg ();
   Reg#(Bit#(12)) r <- mkReg(1);

   rule step;
      Bit#(0) z = 0;
      Bit#(32) a = poly_zero_in(z, 0) + poly_zero_in(r, 12);
      Bit#(32) b = poly_zero_only(z);
      Bit#(12) c = poly_from_zero(z, 0) + poly_from_zero(r, 12);
      r <= c;
      $display("%0d %0d %0d", a, b, c);
      if (r > 20) $finish(0);
   endrule
endmodule
