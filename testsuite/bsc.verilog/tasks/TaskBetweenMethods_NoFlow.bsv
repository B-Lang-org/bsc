// The sub-module of TaskBetweenMethods_TwoMeth with a caller rule that does
// not pass the result of m2 to m1.  The exported relation (m1 SBR m2) cannot
// tell this caller from one that does, so it is rejected too.

interface SubIfc;
   method Action m1(Bit#(32) x);
   method ActionValue#(Bit#(32)) m2();
endinterface

(* synthesize *)
module mkTaskBetweenMethods_NoFlow_Sub (SubIfc);
   method Action m1(Bit#(32) x);
      $display("m1 x=%0d", x);
   endmethod

   method ActionValue#(Bit#(32)) m2();
      let t <- $stime();
      return t;
   endmethod
endmodule

(* synthesize *)
module sysTaskBetweenMethods_NoFlow ();
   SubIfc sub <- mkTaskBetweenMethods_NoFlow_Sub;
   Reg#(Bit#(32)) cnt  <- mkReg(0);
   Reg#(Bit#(32)) last <- mkReg(0);

   rule caller;
      sub.m1(cnt);
      let t <- sub.m2();
      last <= t;
      cnt <= cnt + 1;
   endrule
endmodule
