// Test that rules ordered by system tasks between two interface methods
// cause the submodule to export SBR between those methods.
// Before the fix, mkTaskBetweenMethods_Sub exported m1 CF m2, allowing
// r_read and r_write to fire in the same cycle; Verilog executed sub.r1
// before sub.r2 and printed "w1=x", while Bluesim printed "w1=10".
// With m1 SBR m2, r_read and r_write conflict and execute in separate
// cycles, so both Verilog and Bluesim print "w1=999".

interface SubIfc;
   method Action   m1(Bit#(32) x);
   method Bit#(32) m2();
endinterface

(* synthesize *)
module mkTaskBetweenMethods_Sub (SubIfc);
   Wire#(Bit#(32)) w1 <- mkWire;
   Wire#(Bit#(32)) w2 <- mkWire;

   rule r1;
      $display("sub r1 w1=%0d", w1);
   endrule

   rule r2;
      let t <- $stime();
      w2 <= t;
   endrule

   method Action m1(Bit#(32) x);
      w1 <= x;
   endmethod

   method Bit#(32) m2() = w2;
endmodule

(* synthesize *)
module sysTaskBetweenMethods_Atomic ();
   SubIfc sub <- mkTaskBetweenMethods_Sub;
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
      if (cyc == 3) $finish(0);
   endrule
endmodule
