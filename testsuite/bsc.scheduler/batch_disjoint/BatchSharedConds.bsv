import Vector::*;

// 24 rules with two conditions between them: 12 fire when a is set, 12 when
// it is clear.  Rule i of each group writes register i, so each (ra, rb)
// pair that shares a register must be found mutually exclusive.  There are
// 276 rule pairs and 3 distinct pairs of conditions.
(* synthesize *)
module mkBatchSharedConds(Empty);
   Reg#(Bool) a <- mkReg(False);
   Vector#(12, Reg#(UInt#(16))) rs <- replicateM(mkReg(0));
   for (Integer i = 0; i < 12; i = i + 1)
      rule ra (a);
         rs[i] <= rs[i] + 1;
      endrule
   for (Integer i = 0; i < 12; i = i + 1)
      rule rb (!a);
         rs[i] <= rs[i] + 2;
      endrule
endmodule
