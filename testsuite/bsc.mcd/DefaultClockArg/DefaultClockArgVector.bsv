// An element of a Vector argument can be designated as the default clock
// or reset, by the name of the element

import Vector::*;

(* synthesize *)
(* default_clock = "clks_1", default_reset = "rsts_0" *)
module sysDefaultClockArgVector(Vector#(2, Clock) clks,
                                Vector#(2, Reset) rsts,
                                Empty ifc);
   Reg#(UInt#(8)) ctr <- mkReg(0);

   rule r_tick;
      ctr <= ctr + 1;
   endrule
endmodule
