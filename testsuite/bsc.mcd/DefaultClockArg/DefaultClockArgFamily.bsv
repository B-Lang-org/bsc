// "clock_family" can name the default clock when an argument is designated:
// the designated argument is then in the family of the other clocks

(* synthesize *)
(* default_clock = "clk_a", clock_family = "default_clock, clk_b" *)
(* no_default_reset *)
module sysDefaultClockArgFamily(Clock clk_a, Clock clk_b, Empty ifc);
   Reg#(Bool) ra <- mkReg(False, reset_by noReset);
   Reg#(Bool) rb <- mkReg(False, clocked_by clk_b, reset_by noReset);

   // only legal because clk_a and clk_b are in the same family
   rule r_copy;
      ra <= rb;
   endrule
endmodule
