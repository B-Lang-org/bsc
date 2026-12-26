import "BDPI" function Bool c_pred(Bit#(8) x);

// The condition of the clock-crossing rule is the only place where a
// schedule function calls an imported function
(* synthesize *)
module sysClockCrossingBDPI (Empty);
   Reg#(Bit#(8)) r <- mkReg(0);
   Reg#(Bit#(8)) n <- mkReg(0);

   (* clock_crossing_rule *)
   rule xr (c_pred(n));
      r <= r + 1;
   endrule

   rule fin;
      n <= n + 1;
      if (n == 10) $finish(0);
   endrule
endmodule
