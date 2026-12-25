// Bluesim implements division with runtime helpers called safe_quot
// and safe_rem.  A design is free to import its own C functions under
// those names.  They must not replace the division, and the division
// helpers must not get in the way of calling them.

import "BDPI" function Bit#(32) safe_quot(Bit#(32) a, Bit#(32) b);
import "BDPI" function Bit#(32) safe_rem(Bit#(32) a, Bit#(32) b);

(* synthesize *)
module sysDivImportedNames();

Reg#(Bit#(32)) a <- mkReg(100);
Reg#(Bit#(32)) b <- mkReg(7);

rule test;
  $display("divided  %0d %0d", a / b, a % b);
  $display("imported %0d %0d", safe_quot(a, b), safe_rem(a, b));
  $finish(0);
endrule

endmodule
