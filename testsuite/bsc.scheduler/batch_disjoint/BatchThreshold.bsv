import Vector::*;

// A witness for all conditions is looked for from 32 pairs per condition on.
// 64 rules make 2016 pairs, fewer than 32 * 64; 65 rules make 2080 pairs,
// which is 32 * 65.
(* synthesize *)
module mkBatchBelow(Empty);
   Reg#(UInt#(16)) cnt <- mkReg(0);
   Vector#(64, Reg#(UInt#(16))) rs <- replicateM(mkReg(0));
   for (Integer i = 0; i < 64; i = i + 1)
      rule bump (cnt < fromInteger(i + 1));
         rs[i] <= rs[i] + 1;
      endrule
endmodule

(* synthesize *)
module mkBatchAt(Empty);
   Reg#(UInt#(16)) cnt <- mkReg(0);
   Vector#(65, Reg#(UInt#(16))) rs <- replicateM(mkReg(0));
   for (Integer i = 0; i < 65; i = i + 1)
      rule bump (cnt < fromInteger(i + 1));
         rs[i] <= rs[i] + 1;
      endrule
endmodule
