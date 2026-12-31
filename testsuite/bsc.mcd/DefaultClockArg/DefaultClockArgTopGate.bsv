// The designated default clock of the top-level module can have a gate
// port and be in the same family as a clock argument without a gate port:
// Bluesim simulates the family with one clock, which must be the one that
// is driven

(* synthesize *)
(* default_clock = "clk_a", default_clock_gate = "GATE_A" *)
(* clock_family = "default_clock, clk_b" *)
module sysDefaultClockArgTopGate(Clock clk_a, Clock clk_b, Empty ifc);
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
