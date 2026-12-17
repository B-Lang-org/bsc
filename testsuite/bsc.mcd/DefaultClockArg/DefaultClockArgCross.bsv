// A module with designated default clock and reset arguments can be given
// a clock and a reset which are not the defaults of its parent: its state
// and rules follow the clock which is passed (the time between firings of
// the rule is the period of that clock)

import Clocks::*;

(* synthesize *)
(* default_clock = "clk_in", default_reset = "rst_in" *)
module mkDefaultClockArgCross(Clock clk_in, Reset rst_in, Empty ifc);
   Reg#(UInt#(8)) ctr <- mkReg(0);
   Reg#(Bit#(64)) last <- mkReg(0);

   rule r_tick;
      let t <- $time;
      ctr <= ctr + 1;
      last <= t;
      if (ctr > 0) $display("tick %0d after %0d", ctr, t - last);
      if (ctr == 3) $finish(0);
   endrule
endmodule

(* synthesize *)
module sysDefaultClockArgCross();
   // the default clock of this module has a period of 10
   Clock c2 <- mkAbsoluteClock(7, 30);
   Reset r2 <- mkInitialReset(2, clocked_by c2);
   Empty dut <- mkDefaultClockArgCross(c2, r2);
endmodule
