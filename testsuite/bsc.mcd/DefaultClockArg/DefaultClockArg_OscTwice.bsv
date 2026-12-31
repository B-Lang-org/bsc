// Error: the oscillator port of the designated default clock is named
// both with "default_clock_osc" and with "osc" on the argument

(* synthesize *)
(* default_clock = "clk_in", default_clock_osc = "XCLK" *)
(* no_default_reset *)
module sysDefaultClockArg_OscTwice((* osc = "YCLK" *) Clock clk_in, Empty ifc);
   Reg#(UInt#(8)) ctr <- mkReg(0, reset_by noReset);

   rule r_tick;
      ctr <= ctr + 1;
   endrule
endmodule
