// Error: "default_gate_inhigh" applies to an argument designated as the
// default clock, so a clock with a gate cannot be connected to it

import Clocks::*;

(* synthesize *)
(* default_clock = "clk_in", default_gate_inhigh *)
(* no_default_reset *)
module mkDefaultClockArgGateInhigh(Clock clk_in, Empty ifc);
   Reg#(UInt#(8)) ctr <- mkReg(0, reset_by noReset);

   rule r_tick;
      ctr <= ctr + 1;
   endrule
endmodule

(* synthesize *)
module sysDefaultClockArgGateInhigh();
   GatedClockIfc g <- mkGatedClockFromCC(True);
   Empty dut <- mkDefaultClockArgGateInhigh(g.new_clk);
endmodule
