// The designated default clock of the top-level module can be in the same
// family as another clock argument: Bluesim simulates the family with one
// clock, which must be the one that is driven

(* synthesize *)
(* default_clock = "clk_a" *)
(* clock_family = "clk_a, clk_b" *)
module sysDefaultClockArgTopFamily(Clock clk_a, Clock clk_b, Empty ifc);
   Reg#(UInt#(8)) ctr <- mkReg(0);
   Reg#(UInt#(8)) ctr_b <- mkReg(0, clocked_by clk_b, reset_by noReset);

   rule r_tick;
      ctr <= ctr + 1;
      $display("tick %0d", ctr);
      if (ctr == 3) $finish(0);
   endrule

   rule r_tick_b;
      ctr_b <= ctr_b + 1;
   endrule
endmodule
