import Vector::*;

// 66 rules that all read one counter.  The conditions of the last three can
// hold two by two but not all three together (three Bool registers cannot
// all differ from one another), so the check of all conditions at once
// fails.  Every pair is then decided on its own, and none is exclusive:
// pa and pb write the same register and must conflict.
(* synthesize *)
module mkBatchJointUnsat(Empty);
   Reg#(UInt#(16)) cnt <- mkReg(0);
   Reg#(Bool) a <- mkReg(False);
   Reg#(Bool) b <- mkReg(False);
   Reg#(Bool) c <- mkReg(False);
   Reg#(UInt#(16)) shared_r <- mkReg(0);
   Vector#(66, Reg#(UInt#(16))) rs <- replicateM(mkReg(0));
   for (Integer i = 0; i < 63; i = i + 1)
      rule incr (cnt < fromInteger(i + 1));
         rs[i] <= rs[i] + 1;
      endrule
   rule pa (cnt == 0 && a != b);
      shared_r <= 1;
   endrule
   rule pb (cnt == 0 && b != c);
      shared_r <= 2;
   endrule
   rule pc (cnt == 0 && a != c);
      rs[65] <= 3;
   endrule
endmodule
