// Test direct Action -> ActionValue method ordering: when m1 (void Action)
// runs before m2 (ActionValue) in the submodule's negedge CLK block,
// exporting m1 SBR m2 prevents a single caller rule from feeding m2's output
// back into m1's argument or enable (which read "x" and stale values in
// Verilog before the fix).

interface SubIfc;
   method Action m1(Bit#(32) x);
   method ActionValue#(Bit#(32)) m2();
endinterface

(* synthesize *)
module mkTaskBetweenMethods_TwoMeth_Sub (SubIfc);
   method Action m1(Bit#(32) x);
      $display("m1 x=%0d", x);
   endmethod

   method ActionValue#(Bit#(32)) m2();
      let t <- $stime();
      return t;
   endmethod
endmodule

(* synthesize *)
module sysTaskBetweenMethods_TwoMeth ();
   SubIfc sub <- mkTaskBetweenMethods_TwoMeth_Sub;

   rule caller;
      let t <- sub.m2();
      sub.m1(t);
   endrule
endmodule
