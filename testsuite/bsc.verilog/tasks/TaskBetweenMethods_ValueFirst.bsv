// When the method with the value-returning task is the earlier one (here it
// is declared first), the Verilog assigns the result before the task of the
// other method executes.  The pair stays conflict-free, and one rule can pass
// the result of m2 to m1: both simulators print the number of the cycle.

interface SubIfc;
   method ActionValue#(Bit#(32)) m2();
   method Action m1(Bit#(32) x);
endinterface

(* synthesize *)
module mkTaskBetweenMethods_ValueFirst_Sub (SubIfc);
   method ActionValue#(Bit#(32)) m2();
      let t <- $stime();
      return t;
   endmethod

   method Action m1(Bit#(32) x);
      $display("m1 cycle=%0d", x);
   endmethod
endmodule

(* synthesize *)
module sysTaskBetweenMethods_ValueFirst ();
   SubIfc sub <- mkTaskBetweenMethods_ValueFirst_Sub;
   Reg#(Bit#(4)) cyc <- mkReg(0);

   rule caller (cyc < 4);
      let t <- sub.m2();
      // the task executes in the middle of the cycle in Verilog and at its
      // end in Bluesim
      sub.m1((t + 5) / 10);
   endrule

   rule tick;
      cyc <= cyc + 1;
      if (cyc == 5) $finish(0);
   endrule
endmodule
