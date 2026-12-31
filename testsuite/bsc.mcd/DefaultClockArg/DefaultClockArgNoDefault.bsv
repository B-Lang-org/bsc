// A designated clock cannot also be removed.
(* synthesize, default_clock = "clk_in", no_default_clock *)
module sysDefaultClockArgNoDefault(Clock clk_in, Empty ifc);
endmodule
