// k is p / a only when a is not zero, and no proviso excludes a = 0
interface MulDivIfc#(numeric type a, numeric type p, numeric type b, numeric type q);
   method Bit#(TAdd#(a, 1)) fa;
   method Bit#(TAdd#(p, 1)) fp;
   method Bit#(TAdd#(b, 1)) fb;
   method Bit#(TAdd#(q, 1)) fq;
   method Bit#(8) kval;
endinterface

(* synthesize *)
module mkBadMulDivisor (MulDivIfc#(a, p, b, q)) provisos (Mul#(a, k, p), Mul#(b, k, q));
   method fa = 0;
   method fp = 0;
   method fb = 0;
   method fq = 0;
   method kval = fromInteger(valueOf(k));
endmodule
