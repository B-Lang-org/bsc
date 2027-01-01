// Test that void Action foreign tasks (such as $display) remain unordered by
// default and do not constrain exported method schedules (m1 CF m3), so
// adding debug $display calls to unrelated rules does not introduce G0010 /
// G0021 conflicts in callers.

interface SubIfc;
   method Action m1();
   method Action m2();
   method Action m3();
endinterface

(* synthesize *)
module mkTaskBetweenMethods_VoidCF_Sub (SubIfc);
   Reg#(Bool) rg0 <- mkReg(False);
   Reg#(Bool) rg1 <- mkReg(False);
   Reg#(Bool) rg2 <- mkReg(False);
   Reg#(Bool) rg3 <- mkReg(False);

   rule r1;
      rg1 <= rg3;
      $display("Hello");
   endrule

   rule r2;
      $display("World %h", rg2);
   endrule

   method Action m1();
      rg0 <= rg1;
   endmethod

   method Action m2();
      rg3 <= True;
   endmethod

   method Action m3();
      rg2 <= False;
   endmethod
endmodule

(* synthesize *)
module sysTaskBetweenMethods_VoidCF ();
   SubIfc sub <- mkTaskBetweenMethods_VoidCF_Sub;
   Reg#(Bool) rg0 <- mkReg(False);
   Reg#(Bool) rg1 <- mkReg(False);

   // rg1 forces r_a before r_b, calling m3 before m1; this must compile
   // cleanly without warnings since m1 CF m3.
   rule r_a;
      rg0 <= rg1;
      sub.m3();
   endrule

   rule r_b;
      rg1 <= True;
      sub.m1();
   endrule
endmodule
