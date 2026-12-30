package RoundTripSched;

// Scheduling attributes whose pairs are not listed in the order in which
// the names were first seen.  The encoding keeps each list of pairs as a
// set, so a round trip returns them in another order (frontend.exp).

interface RoundTripSchedIfc;
   method Action a();
   method Action b();
   method Action c();
endinterface

// names its fields before the second module names its rules
typedef struct { Bool ra; Bool rb; } RoundTripSchedNames deriving (Bits);

(* synthesize *)
(* method_scheduling = "(c) CF (b) (b) CF (a)" *)
module mkRoundTripSchedMeth(RoundTripSchedIfc);
   Reg#(Bool) r1 <- mkReg(False);
   Reg#(Bool) r2 <- mkReg(False);
   Reg#(Bool) r3 <- mkReg(False);
   method Action a(); r1 <= True; endmethod
   method Action b(); r2 <= True; endmethod
   method Action c(); r3 <= True; endmethod
endmodule

(* synthesize *)
(* internal_scheduling = "(rb) CF (ra) (ra) CF (ra)" *)
module mkRoundTripSchedRule(Empty);
   Reg#(Bool) r1 <- mkReg(False);
   Reg#(Bool) r2 <- mkReg(False);
   rule ra; r1 <= !r1; endrule
   rule rb; r2 <= !r2; endrule
endmodule

endpackage
