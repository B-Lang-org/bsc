// A rule that makes the same call to an Action method twice makes one
// use of the method, when the method is conflict-free with itself.
// This used to stop bsc with an internal error in resource allocation
// (GitHub issue #1190).
//
// The methods print when they execute.  In Verilog, the two calls are
// one enable of the method's port, so the method executes once.
// Bluesim executes the method once for each call.

interface Sub;
   method Action tick();
   method Action tock(Bool b);
endinterface

(* synthesize *)
module mkRepeatedActionSub(Sub);
   method Action tick();
      $display("tick");
   endmethod

   method Action tock(Bool b);
      $display("tock %b", b);
   endmethod
endmodule

(* synthesize *)
module sysResourceOneRuleRepeatedAction();

   Sub s <- mkRepeatedActionSub;

   Reg#(Bit#(2)) count <- mkReg(0);

   // fires in one cycle, after reset
   rule twice (count == 1);
      s.tick;
      s.tick;
      s.tock(True);
      s.tock(True);
   endrule

   rule step;
      count <= count + 1;
      if (count == 2) $finish(0);
   endrule

endmodule
