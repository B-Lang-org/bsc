// "clock_ancestors" can name the default clock when an argument is
// designated: the relationship holds for the designated argument

import Clocks::*;

(* synthesize *)
(* default_clock = "clk_a", gate_input_clocks = "clk_b" *)
(* clock_ancestors = "default_clock AOF clk_b" *)
(* no_default_reset *)
module mkDefaultClockArgAncestors(Clock clk_a, Clock clk_b, Empty ifc);
   Reg#(UInt#(8)) c1 <- mkReg(0, reset_by noReset);
   Reg#(UInt#(8)) c2 <- mkReg(0, clocked_by clk_b, reset_by noReset);

   // only legal because clk_a and clk_b are in the same family
   rule r_copy;
      c1 <= c2;
   endrule
endmodule

(* synthesize *)
module sysDefaultClockArgAncestors();
   Clock clk <- exposeCurrentClock;
   GatedClockIfc g <- mkGatedClockFromCC(True);
   Empty dut <- mkDefaultClockArgAncestors(clk, g.new_clk);
endmodule
