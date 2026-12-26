// The clock argument is in the family of the default clock, so the two
// clocks share a schedule (and either could be the clock which is used
// to name it)
(* synthesize *)
(* clock_family = "default_clock, clk2" *)
module sysClkFamilyArg(Clock clk2, Empty ifc);

   Reg#(UInt#(8)) count  <- mkReg(0);
   Reg#(UInt#(8)) count2 <- mkReg(0, clocked_by clk2, reset_by noReset);

   rule incr;
      count <= count + 1;
      $display("tick %0d", count);
      if (count == 3) $finish(0);
   endrule

   rule incr2;
      count2 <= count2 + 1;
   endrule

endmodule
