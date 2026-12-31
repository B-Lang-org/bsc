// Error: the ancestor relationship given for a designated default clock is
// checked where the module is instantiated

import Clocks::*;

(* synthesize *)
(* default_clock = "clk_a", gate_input_clocks = "clk_b" *)
(* clock_ancestors = "default_clock AOF clk_b" *)
(* no_default_reset *)
module mkDefaultClockArgAncestors_Unrelated(Clock clk_a, Clock clk_b, Empty ifc);
   Reg#(UInt#(8)) c1 <- mkReg(0, reset_by noReset);
   Reg#(UInt#(8)) c2 <- mkReg(0, clocked_by clk_b, reset_by noReset);

   rule r_copy;
      c1 <= c2;
   endrule
endmodule

(* synthesize *)
module sysDefaultClockArgAncestors_Unrelated();
   Clock clk <- exposeCurrentClock;
   // not derived from the clock which is passed as the default clock
   Clock other <- mkAbsoluteClock(7, 13);
   Empty dut <- mkDefaultClockArgAncestors_Unrelated(clk, other);
endmodule
