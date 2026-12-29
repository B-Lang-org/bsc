// With -passthrough-assertions, an assertion that has no pass or fail
// statement becomes a rule whose only foreign call is $SVA.  The Verilog
// back end writes it as an assertion statement outside the block of the
// tasks, so it has no order with the task of rule r2, and m1 stays
// conflict-free with m2.

import SVA::*;

interface SubIfc;
   method Action   m1(Bool b);
   method Bit#(32) m2();
endinterface

(* synthesize *)
module mkTaskBetweenMethods_Sva (SubIfc);
   Wire#(Bool) w1 <- mkDWire(True);
   Wire#(Bit#(32)) w2 <- mkDWire(0);

   assert property (w1);

   rule r2;
      let t <- $stime();
      w2 <= t;
   endrule

   method Action m1(Bool b);
      w1 <= b;
   endmethod

   method Bit#(32) m2() = w2;
endmodule
