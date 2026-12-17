// The defaults can also be named in "clocked_by" and "reset_by" when the
// designated arguments are elements of Vector arguments

import Vector::*;

(* synthesize *)
(* default_clock = "clks_1", default_reset = "rsts_0" *)
module sysDefaultClockArgAliasVector(Vector#(2, Clock) clks,
                                     Vector#(2, Reset) rsts,
                                     (* clocked_by = "default_clock",
                                        reset_by = "default_reset" *)
                                     Bool x,
                                     Empty ifc);
   Reg#(Bool) r <- mkReg(False);

   rule r_copy;
      r <= x;
   endrule
endmodule
