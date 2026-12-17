// The top-level module of a Bluesim simulation can designate arguments as
// its default clock and reset: the simulator drives the designated clock
// (here, with a port name given by "default_clock_osc") and applies the
// reset at the start

(* synthesize *)
(* default_clock = "clk_in", default_reset = "rst_in" *)
(* default_clock_osc = "XCLK" *)
module sysDefaultClockArgTop(Clock clk_in, Reset rst_in, Empty ifc);
   Reg#(UInt#(8)) ctr <- mkReg(0);

   rule r_tick;
      ctr <= ctr + 1;
      $display("tick %0d", ctr);
      if (ctr == 3) $finish(0);
   endrule
endmodule
