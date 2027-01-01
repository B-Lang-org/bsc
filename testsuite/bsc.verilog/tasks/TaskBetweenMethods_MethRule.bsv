// Test that system-task ordering between an interface method (m1) and an
// internal rule (r2) feeding another method (m2) exports m1 SBR m2: the
// method and the rule are in the same clock domain, and the order reaches
// m2 through the rule.

interface SubIfc;
   method Action   m1(Bit#(32) x);
   method Bit#(32) m2();
endinterface

(* synthesize *)
module mkTaskBetweenMethods_MethRule_Sub (SubIfc);
   Wire#(Bit#(32)) w2 <- mkWire;

   rule r2;
      let t <- $stime();
      w2 <= t;
   endrule

   method Action m1(Bit#(32) x);
      $display("m1 x=%0d", x);
   endmethod

   method Bit#(32) m2() = w2;
endmodule

(* synthesize *)
module sysTaskBetweenMethods_MethRule ();
   SubIfc sub <- mkTaskBetweenMethods_MethRule_Sub;

   rule caller;
      sub.m1(sub.m2());
   endrule
endmodule
