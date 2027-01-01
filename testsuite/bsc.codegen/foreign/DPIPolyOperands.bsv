// Operands of the wrapper of a polymorphic function: an operand that is
// passed by value (a Bool) beside one that is passed by pointer, and a C
// function with the name that the wrapper would give to a parameter.

import "BDPI" function Bit#(n) poly_sel(Bit#(n) x, Bool up);
import "BDPI" function Bit#(n) a1(Bit#(n) x, Bit#(8) y);

(* synthesize *)
module sysDPIPolyOperands ();
   Reg#(Bit#(12)) r  <- mkReg(1);
   Reg#(Bool)     up <- mkReg(False);

   rule step;
      r  <= a1(poly_sel(r, up), 2);
      up <= !up;
      $display("%0d", r);
      if (r > 20) $finish(0);
   endrule
endmodule
