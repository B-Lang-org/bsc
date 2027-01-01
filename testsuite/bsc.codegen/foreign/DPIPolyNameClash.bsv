// The import of a polymorphic function is named after the function and
// the widths of the use.  That can be the name of another function.

import "BDPI" function Bit#(n) poly_id(Bit#(n) x);
import "BDPI" function Bit#(8) poly_id__w8_w8(Bit#(8) x);

(* synthesize *)
module sysDPIPolyNameClash ();
   Reg#(Bit#(8)) r <- mkReg(1);
   Reg#(Bit#(8)) q <- mkReg(2);

   rule step;
      r <= poly_id(r);
      q <= poly_id__w8_w8(q);
      if (r == 5) $finish(0);
   endrule
endmodule
