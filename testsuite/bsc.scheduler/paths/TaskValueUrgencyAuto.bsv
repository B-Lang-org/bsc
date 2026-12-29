// Test that APaths tracks paths through a task from the ATaskAction (enable,
// condition, and arguments) to the def that holds its ATaskValue.  Before the
// fix, mkTaskValueUrgencyAuto_Sub exported no path from setArg to getOut, so
// bsc chose the urgency of r_a and r_b arbitrarily (warning G0010; here the
// rule declared first, r_a), producing a wrong Verilog simulation
// (0, 1, 2, 3, 4) and a Bluesim internal error (cycle in combsched).
// With the fix, (setArg_x, EN_setArg) -> getOut forces r_b more urgent than
// r_a, and both Verilog and Bluesim output 0, 10, 11, 21, 22.
// The test tells the two apart only because r_a is declared before r_b.

interface TaskSubIfc;
   method Action   setArg(Bit#(32) x);
   method Bit#(32) getOut();
endinterface

(* synthesize *)
module mkTaskValueUrgencyAuto_Sub (TaskSubIfc);
   Wire#(Bit#(32)) w <- mkDWire(0);
   Wire#(Bit#(32)) outW <- mkBypassWire;

   rule r_run;
      Bit#(32) r <- $swriteAV("%0d", w);
      outW <= r;
   endrule

   method Action setArg(Bit#(32) x);
      w <= x;
   endmethod

   method Bit#(32) getOut() = outW;
endmodule

(* synthesize *)
module sysTaskValueUrgencyAuto ();
   TaskSubIfc sub <- mkTaskValueUrgencyAuto_Sub;
   Reg#(Bit#(8)) x <- mkReg(0);
   Reg#(Bool) toggle <- mkReg(True);
   Reg#(Bit#(4)) cyc <- mkReg(0);

   rule r_a (sub.getOut() != 32'h00000037); // "7" == 0x37
      x <= x + 1;
      toggle <= !toggle;
   endrule

   rule r_b (toggle);
      x <= x + 10;
      toggle <= !toggle;
      sub.setArg(7);
   endrule

   rule tick;
      $display("cyc=%0d x=%0d", cyc, x);
      cyc <= cyc + 1;
      if (cyc == 4) $finish(0);
   endrule
endmodule
