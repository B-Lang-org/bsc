// The warning about system tasks called by interface methods (G0020)
// lists the positions of the calls.

interface Ifc;
   method Action plain();
   method Action timed();
   method Action picked();
endinterface

(* synthesize *)
module sysMethodTaskPositions(Ifc);
   Reg#(Bool) rg0 <- mkReg(False);
   Reg#(Bool) rg1 <- mkReg(False);
   Integer k = 0;

   // one task
   method Action plain();
      $display("plain");
   endmethod

   // a task and a system function in its argument
   method Action timed();
      $display("timed %d", $time);
   endmethod

   // the task that remains when a condition is decided at elaboration
   method Action picked();
      Action a = (k == 1)
                 ? noAction
                 : $display("picked");
      if (rg0) a;
      if (rg1) a;
   endmethod
endmodule
