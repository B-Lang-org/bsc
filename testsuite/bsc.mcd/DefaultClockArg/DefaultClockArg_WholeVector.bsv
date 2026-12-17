// Error: a whole Vector argument cannot be designated as the default
// clock (an element of it can be)

import Vector::*;

(* synthesize *)
(* default_clock = "clks" *)
module sysDefaultClockArg_WholeVector(Vector#(2, Clock) clks, Empty ifc);
   rule r_disp;
      $display("Hello");
   endrule
endmodule
