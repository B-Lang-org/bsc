import Vector::*;

// 66 rules that all read one counter.  64 can fire together; the two in the
// middle are mutually exclusive and write the same register.  The first
// pairs are satisfiable, the conditions cannot all hold together, so every
// pair must still be decided on its own: xa and xb must not conflict.
(* synthesize *)
module mkBatchOnePairDisjoint(Empty);
   Reg#(UInt#(16)) cnt <- mkReg(0);
   Reg#(Bool) flag <- mkReg(False);
   Reg#(UInt#(16)) shared_r <- mkReg(0);
   Vector#(66, Reg#(UInt#(16))) rs <- replicateM(mkReg(0));
   for (Integer i = 0; i < 32; i = i + 1)
      rule incr (cnt < fromInteger(i + 1));
         rs[i] <= rs[i] + 1;
      endrule
   rule xa (cnt == 0 && flag);
      shared_r <= 1;
   endrule
   rule xb (cnt == 0 && !flag);
      shared_r <= 2;
   endrule
   for (Integer i = 34; i < 66; i = i + 1)
      rule incr2 (cnt < fromInteger(i + 1));
         rs[i] <= rs[i] + 1;
      endrule
endmodule
