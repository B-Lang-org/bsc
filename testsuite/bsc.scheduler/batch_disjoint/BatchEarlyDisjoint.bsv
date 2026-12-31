// 66 rules that are mutually exclusive two by two and write one register.
// The first pair checked is already disjoint, so no witness for all
// conditions is looked for, and every pair must be proven exclusive: no two
// rules may conflict.
(* synthesize *)
module mkBatchEarlyDisjoint(Empty);
   Reg#(UInt#(16)) st <- mkReg(0);
   Reg#(UInt#(16)) shared_r <- mkReg(0);
   for (Integer i = 0; i < 66; i = i + 1)
      rule bump (st == fromInteger(i));
         shared_r <= fromInteger(i);
      endrule
endmodule
