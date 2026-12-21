// A rule that makes the same call to an Action method twice makes one
// use of the method, when the method is conflict-free with itself.
// This used to stop bsc with an internal error in resource allocation
// (GitHub issue #1190).

interface Sub;
   method Action tick();
   method Action tock(Bool b);
endinterface

(* synthesize *)
module mkRepeatedActionSub(Sub);
   method Action tick();
      noAction;
   endmethod

   method Action tock(Bool b);
      noAction;
   endmethod
endmodule

(* synthesize *)
module sysResourceOneRuleRepeatedAction();

   Sub s <- mkRepeatedActionSub;

   rule twice;
      s.tick;
      s.tick;
      s.tock(True);
      s.tock(True);
      $display("done");
      $finish(0);
   endrule

endmodule
