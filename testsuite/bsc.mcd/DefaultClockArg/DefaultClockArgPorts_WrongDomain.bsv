// Error: arguments without "clocked_by" and "reset_by" attributes are in
// the domain of the designated default clock, so a reset, a value and an
// inout from another clock domain cannot be connected to them

import Clocks::*;
import TriState::*;

(* synthesize *)
(* default_clock = "clk_in", default_reset = "rst_in" *)
module mkDefaultClockArgPorts_WrongDomain(Clock clk_in, Reset rst_in,
                                          Reset rst2, Bool x,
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

(* synthesize *)
module sysDefaultClockArgPorts_WrongDomain();
   Clock c2 <- mkAbsoluteClock(7, 13);
   Reset r2 <- mkInitialReset(2, clocked_by c2);
   // these are in the domain of the default clock of this module, not c2
   Reset r3 <- mkInitialReset(3);
   Reg#(Bool) src <- mkReg(False);
   TriState#(Bit#(4)) ts <- mkTriState(False, 0);
   Empty dut <- mkDefaultClockArgPorts_WrongDomain(c2, r2, r3, src, ts.io);
endmodule
