// The options attribute asks to demote all errors, but a message flag of a
// module does not reach the compiler's error handler, so the always_enabled
// conflict stays an error.  It must be reported like any other scheduling
// error, with the schedule dump that its text points to.

interface Ifc;
   method Action a;
   method Action b;
   method Bit#(8) cur;
endinterface

(* synthesize, always_ready, always_enabled, options = "-demote-errors ALL" *)
module sysAlwaysEnabledConflictOption(Ifc);
   Reg#(Bit#(8)) c <- mkReg(0);

   method Action a;
      c <= c + 1;
   endmethod

   method Action b;
      c <= c + 2;
   endmethod

   method cur = c;
endmodule
