// Test that an explicit descending_urgency conflicting with a path through
// a task (ATaskAction -> ATaskValue) across a submodule boundary is rejected
// with G0030 in both Verilog and Bluesim.

interface TaskSubIfc;
   method Action   setArg(Bit#(32) x);
   method Bit#(32) getOut();
endinterface

(* synthesize *)
module mkTaskValueUrgencyLoop_Sub (TaskSubIfc);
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
module sysTaskValueUrgencyLoop ();
   TaskSubIfc sub <- mkTaskValueUrgencyLoop_Sub;
   Reg#(Bit#(8)) x <- mkReg(0);

   (* descending_urgency = "r_a, r_b" *)
   rule r_a (sub.getOut() != 32'h00000037);
      x <= x + 1;
   endrule

   rule r_b;
      x <= x + 10;
      sub.setArg(7);
   endrule
endmodule
