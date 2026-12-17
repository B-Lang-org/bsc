// When arguments are designated as the default clock and reset, the
// "clocked_by" and "reset_by" attributes of other arguments (here a reset,
// a port and an inout) can still refer to the defaults by the names
// "default_clock" and "default_reset"

import Clocks::*;
import TriState::*;

(* synthesize *)
(* default_clock = "clk_in", default_reset = "rst_in" *)
module mkDefaultClockArgAlias(Clock clk_in, Reset rst_in,
                              (* clocked_by = "default_clock" *)
                              Reset rst2,
                              (* clocked_by = "default_clock",
                                 reset_by = "default_reset" *)
                              Bool x,
                              (* clocked_by = "default_clock",
                                 reset_by = "default_reset" *)
                              Inout#(Bit#(4)) io,
                              Empty ifc);
   Reg#(Bool) r <- mkReg(False);
   Reg#(Bool) r2 <- mkReg(False, reset_by rst2);

   rule r_copy;
      r <= x;
   endrule

   rule r_flip;
      r2 <= !r2;
   endrule
endmodule

// The port and the inout are in the domain of the designated clock and
// reset, so they are connected to values from the domain of the clock
// which is passed as that argument
(* synthesize *)
module sysDefaultClockArgAlias();
   Clock c2 <- mkAbsoluteClock(7, 13);
   Reset r2 <- mkInitialReset(2, clocked_by c2);
   Reset r3 <- mkInitialReset(3, clocked_by c2);
   Reg#(Bool) src <- mkReg(False, clocked_by c2, reset_by r2);
   TriState#(Bit#(4)) ts <- mkTriState(False, 0, clocked_by c2, reset_by r2);
   Empty dut <- mkDefaultClockArgAlias(c2, r2, r3, src, ts.io);
endmodule
