import Vector::*;

// 136 rules, one for each two of 17 four-bit registers, which fire when the
// two differ.  Any two of the conditions can hold together, but not all of
// them: 17 registers cannot all differ in 16 values.  That is costly for a
// solver to establish, so the batch must not ask it.  No model of the first
// pairs is a witness, and every pair is decided on its own.
(* synthesize *)
module mkBatchPairwiseOnly(Empty);
   Reg#(Bool) en <- mkReg(False);
   Vector#(17, Reg#(UInt#(4))) r <- replicateM(mkReg(0));
   Vector#(136, Reg#(UInt#(16))) outs <- replicateM(mkReg(0));
   Integer k = 0;
   for (Integer i = 0; i < 17; i = i + 1)
      for (Integer j = i + 1; j < 17; j = j + 1) begin
         rule diff (en && r[i] != r[j]);
            outs[k] <= outs[k] + 1;
         endrule
         k = k + 1;
      end
endmodule
