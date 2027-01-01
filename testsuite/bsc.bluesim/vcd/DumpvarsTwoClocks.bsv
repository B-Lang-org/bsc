import Clocks::*;

// $dumpvars sets up the events of all clocks again, while a rule of one of
// the clocks runs.  The rules of that clock must still fire once per cycle.

(* synthesize *)
module sysDumpvarsTwoClocks();
   Reg#(Bit#(8)) count <- mkReg(0);

   Clock slow <- mkAbsoluteClock(3, 14);
   Reset slowReset <- mkInitialReset(2, clocked_by slow);
   Reg#(Bit#(5)) slowCount <- mkReg(0, clocked_by slow, reset_by slowReset);

   rule stepSlow;
      slowCount <= slowCount + 1;
   endrule

   rule step;
      count <= count + 1;
      $display("%0t: %0d", $time, count);
   endrule

   rule dump (count == 2);
      $dumpfile("sysDumpvarsTwoClocks.vcd");
      $dumpvars;
   endrule

   rule done (count == 6);
      $finish(0);
   endrule
endmodule
