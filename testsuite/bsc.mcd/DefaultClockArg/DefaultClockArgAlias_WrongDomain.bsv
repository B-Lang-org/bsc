// Error: the port is in the domain of the designated default clock (named
// as "default_clock" in its "clocked_by" attribute), so a value from
// another clock domain cannot be connected to it

import Clocks::*;

(* synthesize *)
(* default_clock = "clk_in", default_reset = "rst_in" *)
module mkDefaultClockArgAlias_WrongDomain(Clock clk_in, Reset rst_in,
                                          (* clocked_by = "default_clock",
                                             reset_by = "default_reset" *)
                                          Bool x,
                                          Empty ifc);
   Reg#(Bool) r <- mkReg(False);

   rule r_copy;
      r <= x;
   endrule
endmodule

(* synthesize *)
module sysDefaultClockArgAlias_WrongDomain();
   Clock c2 <- mkAbsoluteClock(7, 13);
   Reset r2 <- mkInitialReset(2, clocked_by c2);
   // clocked by the default clock of this module, not by c2
   Reg#(Bool) src <- mkReg(False);
   Empty dut <- mkDefaultClockArgAlias_WrongDomain(c2, r2, src);
endmodule
