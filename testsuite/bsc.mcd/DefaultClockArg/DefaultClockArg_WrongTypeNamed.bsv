// Error: the "default_clock" value names an argument which is not a Clock.
// The error is reported for "default_clock", although another attribute
// for the default clock is written first.

(* synthesize *)
(* default_clock_osc = "XCLK", default_clock = "rst_in" *)
module sysDefaultClockArg_WrongTypeNamed(Clock clk_in, Reset rst_in, Empty ifc);
   rule r_disp;
      $display("Hello");
   endrule
endmodule
