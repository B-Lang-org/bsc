import Clocks::*;

(* synthesize *)
module mkSharedLeaf (Empty);
   Reg#(Bit#(8)) cnt <- mkReg(0);

   rule incr (cnt < 20);
      cnt <= cnt + 1;
   endrule

   rule done (cnt == 5);
      $display("%m: cnt is 5");
   endrule
endmodule

// One instance of the submodule
(* synthesize *)
module sysSharedOneClock (Empty);
   Empty a <- mkSharedLeaf;

   Reg#(Bit#(8)) n <- mkReg(0);

   rule fin;
      n <= n + 1;
      if (n == 30) $finish(0);
   endrule
endmodule

// Two instances of the submodule, on two clocks
(* synthesize *)
module sysSharedTwoClocks (Empty);
   Clock c2 <- mkAbsoluteClock(7, 13);
   Reset r2 <- mkAsyncResetFromCR(2, c2);

   Empty a <- mkSharedLeaf;
   Empty b <- mkSharedLeaf(clocked_by c2, reset_by r2);

   Reg#(Bit#(8)) n <- mkReg(0);

   rule fin;
      n <= n + 1;
      if (n == 30) $finish(0);
   endrule
endmodule
