// Two rules with exclusive conditions, and two rules without a condition
// that write one register under the same two conditions.  The batch finds
// the first two rules disjoint.  The later query about the two writes has
// the same two conditions and must get the same answer: the writes do not
// conflict.
(* synthesize *)
module mkBatchLaterQuery(Empty);
   Reg#(UInt#(16)) cnt <- mkReg(0);
   Reg#(Bool) flag <- mkReg(False);
   Reg#(UInt#(16)) ra <- mkReg(0);
   Reg#(UInt#(16)) rb <- mkReg(0);
   Reg#(UInt#(16)) shared_r <- mkReg(0);

   rule xa (cnt == 0 && flag);
      ra <= ra + 1;
   endrule
   rule xb (cnt == 0 && !flag);
      rb <= rb + 1;
   endrule
   rule wa;
      if (cnt == 0 && flag) shared_r <= 1;
   endrule
   rule wb;
      if (cnt == 0 && !flag) shared_r <= 2;
   endrule
endmodule
