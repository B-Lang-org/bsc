// With DPI, a polymorphic function is not imported under its C name, so
// a module can have an object with that name.  A function that is not
// polymorphic is imported under its C name.

import "BDPI" process = function Action put_poly(Bit#(n) x, Bit#(32) size);
import "BDPI" mailbox = function Action put_byte(Bit#(8) x);

(* synthesize *)
module sysDPIPolyStdName ();
   Reg#(Bit#(12)) process <- mkReg(0);

   rule step;
      put_poly(process, 12);
      put_byte(truncate(process));
      process <= process + 1;
      if (process > 2) $finish(0);
   endrule
endmodule
