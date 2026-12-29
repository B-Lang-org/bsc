// Two rules of a caller can use the two methods of an SBR pair in the same
// cycle, in the order of the relation: r_put calls m1, and r_get stores the
// result of m2, which is the task result of the same cycle.  (With a
// conflict between m1 and m2, only one of the two rules could fire.)

interface SubIfc;
   method Action   m1(Bit#(32) x);
   method Bit#(32) m2();
endinterface

(* synthesize *)
module mkTaskBetweenMethods_Forward_Sub (SubIfc);
   Wire#(Bit#(32)) w2 <- mkDWire(0);

   rule r2;
      let t <- $stime();
      // the number of the cycle (the task executes in the middle of the
      // cycle in Verilog and at its end in Bluesim)
      w2 <= (t + 5) / 10;
   endrule

   method Action m1(Bit#(32) x);
      $display("m1 x=%0d", x);
   endmethod

   method Bit#(32) m2() = w2;
endmodule

(* synthesize *)
module sysTaskBetweenMethods_Forward ();
   SubIfc sub <- mkTaskBetweenMethods_Forward_Sub;
   Reg#(Bit#(32)) cyc <- mkReg(0);
   Reg#(Bit#(32)) got <- mkReg(0);
   Reg#(Bit#(32)) sum <- mkReg(0);

   rule r_put (cyc < 4);
      sub.m1(cyc);
   endrule

   rule r_get (cyc < 4);
      got <= sub.m2();
      sum <= sum + sub.m2();
   endrule

   rule tick;
      cyc <= cyc + 1;
      if (cyc == 5) begin
         $display("got=%0d sum=%0d", got, sum);
         $finish(0);
      end
   endrule
endmodule
