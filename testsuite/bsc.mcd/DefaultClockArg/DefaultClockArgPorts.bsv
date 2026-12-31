// Arguments without "clocked_by" and "reset_by" attributes (here a reset,
// a port and an inout) are in the domain of the default clock and reset,
// which are the designated arguments

import Clocks::*;
import TriState::*;

(* synthesize *)
(* default_clock = "clk_in", default_reset = "rst_in" *)
module mkDefaultClockArgPorts(Clock clk_in, Reset rst_in,
                              Reset rst2, Bool x, Inout#(Bit#(4)) io,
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

(* synthesize *)
module sysDefaultClockArgPorts();
   Clock c2 <- mkAbsoluteClock(7, 13);
   Reset r2 <- mkInitialReset(2, clocked_by c2);
   Reset r3 <- mkInitialReset(3, clocked_by c2);
   Reg#(Bool) src <- mkReg(False, clocked_by c2, reset_by r2);
   TriState#(Bit#(4)) ts <- mkTriState(False, 0, clocked_by c2, reset_by r2);
   Empty dut <- mkDefaultClockArgPorts(c2, r2, r3, src, ts.io);
endmodule
