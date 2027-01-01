// Test that a single caller rule cannot invoke both m1 and m2 when internal
// rules ordered by system tasks sit between them (m1 SBR m2).

interface SubIfc;
   method Action   m1(Bit#(32) x);
   method Bit#(32) m2();
endinterface

(* synthesize *)
module mkTaskBetweenMethods_OneRule_Sub (SubIfc);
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
module sysTaskBetweenMethods_OneRule ();
   SubIfc sub <- mkTaskBetweenMethods_OneRule_Sub;

   rule caller;
      sub.m1(sub.m2());
   endrule
endmodule
