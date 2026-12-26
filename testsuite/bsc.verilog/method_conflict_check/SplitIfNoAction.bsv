import FIFO::*;

interface SplitIfNoAction;
   method Action a(Bool sel);
   method Action b;
endinterface

(* synthesize, preempts = "a, b" *)
module mkSplitIfNoAction (SplitIfNoAction);
   FIFO#(Bit#(8)) f <- mkFIFO;
   method Action a(Bool sel);
      if (sel) f.enq(1);
      else noAction;
   endmethod
   method Action b;
      noAction;
   endmethod
endmodule

interface UnclockedConflict;
   method Action a;
   method Action b;
endinterface

(* synthesize, no_default_clock, no_default_reset, preempts = "a, b" *)
module mkUnclockedConflict (UnclockedConflict);
   method Action a; noAction; endmethod
   method Action b; noAction; endmethod
endmodule
