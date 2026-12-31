import Vector::*;

// 66 rules whose conditions can all hold together: more than 32 pairs per
// condition, so a witness for all conditions is looked for, and found.
// Rules 40 and 41 write the same register and are not mutually exclusive:
// they must conflict.
(* synthesize *)
module mkBatchAllSat(Empty);
   Reg#(UInt#(16)) cnt <- mkReg(0);
   Reg#(UInt#(16)) shared_r <- mkReg(0);
   Vector#(66, Reg#(UInt#(16))) rs <- replicateM(mkReg(0));
   for (Integer i = 0; i < 66; i = i + 1)
      rule bump (cnt < fromInteger(i + 1));
         if (i == 40 || i == 41)
            shared_r <= fromInteger(i);
         else
            rs[i] <= rs[i] + 1;
      endrule
endmodule
