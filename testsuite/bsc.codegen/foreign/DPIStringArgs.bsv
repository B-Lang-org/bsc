// With -use-dpi, only a polymorphic argument of zero width has no operand.  An
// empty string also has size zero, and the size of the other strings is not
// known.

import "BDPI" function Action log_msg(String s, Bit#(32) x);
import "BDPI" function Action log_poly(String s, Bit#(n) v);

(* synthesize *)
module sysDPIStringArgs #(parameter String name)(Empty);
   Reg#(Bit#(32)) x <- mkReg(7);
   Reg#(Bool) b <- mkReg(False);

   rule r;
      $display("[%s] x=%d", "", x);
      $display("%s", b ? "abc" : "de");
      $display("%s", name);
      log_msg("", x);
      log_msg(name, x);
      log_poly("", x);
      b <= !b;
   endrule
endmodule
