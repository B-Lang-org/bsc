// 400 rules that are mutually exclusive two by two and write one register:
// 79,800 pairs, each of which is proven exclusive and entered in the result.
// The result must be built as the pairs are decided.  Built lazily, it
// overflows a small stack when it is first used.
(* synthesize *)
module mkBatchManyExclusive(Empty);
   Reg#(UInt#(16)) st <- mkReg(0);
   Reg#(UInt#(16)) shared_r <- mkReg(0);
   for (Integer i = 0; i < 400; i = i + 1)
      rule bump (st == fromInteger(i));
         shared_r <= fromInteger(i);
      endrule
endmodule
