import Vector::*;

// 600 rules that all read one counter: 179,700 rule pairs.  The two rules in
// the middle are mutually exclusive, so the conditions cannot all hold
// together and every pair is checked on its own.
(* synthesize *)
module mkBatchManyPairs(Empty);
   Reg#(UInt#(16)) cnt <- mkReg(0);
   Reg#(Bool) flag <- mkReg(False);
   Vector#(600, Reg#(UInt#(16))) rs <- replicateM(mkReg(0));
   for (Integer i = 0; i < 300; i = i + 1)
      rule incr (cnt < fromInteger(i + 1));
         rs[i] <= rs[i] + 1;
      endrule
   rule xa (cnt == 0 && flag);
      rs[300] <= 1;
   endrule
   rule xb (cnt == 0 && !flag);
      rs[301] <= 2;
   endrule
   for (Integer i = 302; i < 600; i = i + 1)
      rule incr2 (cnt < fromInteger(i + 1));
         rs[i] <= rs[i] + 1;
      endrule
endmodule
