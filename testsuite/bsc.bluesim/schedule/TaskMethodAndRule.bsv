// A submodule in which a rule and the method "show" both call a system
// task, and the rule must execute before the method "set".  The rule "go"
// calls both methods, so an order of "show" before the submodule's rule
// would make a cycle with the order of that rule before "set".

interface TaskMethodAndRule_Sub;
   method Action show();
   method Action set(Bit#(8) v);
endinterface

(* synthesize *)
module mkTaskMethodAndRule_Sub (TaskMethodAndRule_Sub);
   Reg#(Bit#(8)) x <- mkReg(0);
   Reg#(Bit#(8)) sum <- mkReg(0);

   rule r;
      $display("rule x = %0d", x);
      sum <= sum + x;
   endrule

   method Action show();
      $display("show");
   endmethod

   method Action set(Bit#(8) v);
      x <= v;
   endmethod
endmodule

(* synthesize *)
module sysTaskMethodAndRule ();
   TaskMethodAndRule_Sub s <- mkTaskMethodAndRule_Sub;
   Reg#(Bit#(8)) n <- mkReg(0);

   rule go;
      s.show;
      s.set(n);
      n <= n + 1;
      if (n == 3) $finish(0);
   endrule
endmodule
