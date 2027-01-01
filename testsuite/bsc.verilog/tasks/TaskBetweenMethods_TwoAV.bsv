// Test two ActionValue tasks in rules between interface methods (no $display
// in the submodule).  Before the fix, mkTaskBetweenMethods_TwoAV_Sub exported
// m1 CF m2, so r_read and r_write fired in the same cycle; in Verilog, r1's
// $swriteAV ran before r2's $stime and latched "x" into a real hardware
// register, while Bluesim latched "10".  With m1 SBR m2, both Verilog and
// Bluesim latch "999".

interface SubIfc;
   method Action   m1(Bit#(32) x);
   method Bit#(32) m2();
   method Bit#(32) getLatched();
endinterface

(* synthesize *)
module mkTaskBetweenMethods_TwoAV_Sub (SubIfc);
   Wire#(Bit#(32)) w1 <- mkWire;
   Wire#(Bit#(32)) w2 <- mkWire;
   Reg#(Bit#(32)) latched <- mkReg(0);

   rule r1;
      Bit#(32) s <- $swriteAV("%0d", w1);
      latched <= s;
   endrule

   rule r2;
      let t <- $stime();
      w2 <= t;
   endrule

   method Action m1(Bit#(32) x);
      w1 <= x;
   endmethod

   method Bit#(32) m2() = w2;
   method Bit#(32) getLatched() = latched;
endmodule

(* synthesize *)
module sysTaskBetweenMethods_TwoAV ();
   SubIfc sub <- mkTaskBetweenMethods_TwoAV_Sub;
   Wire#(Bit#(32)) pass <- mkDWire(999);
   Reg#(Bool) done1 <- mkReg(False);
   Reg#(Bool) done2 <- mkReg(False);
   Reg#(Bit#(4)) cyc <- mkReg(0);

   (* descending_urgency = "r_read, r_write" *)
   rule r_read (!done1);
      pass <= sub.m2();
      done1 <= True;
   endrule

   rule r_write (!done2);
      sub.m1(pass);
      done2 <= True;
   endrule

   rule tick;
      cyc <= cyc + 1;
      if (cyc == 3) begin
         $display("latched=%0s", sub.getLatched());
         $finish(0);
      end
   endrule
endmodule
