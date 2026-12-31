// Error: the "default_clock" value does not name an argument.
// The error is reported for "default_clock", although another attribute
// for the default clock is written first.

(* synthesize *)
(* default_gate_inhigh, default_clock = "bogus" *)
module sysDefaultClockArg_NoSuchArgNamed(Clock clk_in, Empty ifc);
   rule r_disp;
      $display("Hello");
   endrule
endmodule
