// Test that users who want a fixed order of void Action foreign tasks
// (such as $display) across a synthesized boundary can ask for it with
// (* execution_order *), which exports m1 SBR m3.

interface SubIfc;
   method Action m1();
   method Action m3();
endinterface

(* synthesize *)
module mkTaskBetweenMethods_VoidExecOrder_Sub (SubIfc);
   Reg#(Bool) rg0 <- mkReg(False);
   Reg#(Bool) rg1 <- mkReg(False);
   Reg#(Bool) rg2 <- mkReg(False);

   (* execution_order = "r1, r2" *)
   rule r1;
      rg1 <= True;
      $display("Hello");
   endrule

   rule r2;
      $display("World %h", rg2);
   endrule

   method Action m1();
      rg0 <= rg1;
   endmethod

   method Action m3();
      rg2 <= False;
   endmethod
endmodule

(* synthesize *)
module sysTaskBetweenMethods_VoidExecOrder ();
   SubIfc sub <- mkTaskBetweenMethods_VoidExecOrder_Sub;

   rule caller;
      sub.m1();
      sub.m3();
   endrule
endmodule
