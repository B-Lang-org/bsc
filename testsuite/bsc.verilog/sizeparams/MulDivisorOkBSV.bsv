// k is p / a, and a proviso states that a is at least 1
interface MulDivIfc#(numeric type a, numeric type p);
   method Bit#(TAdd#(a, 1)) fa;
   method Bit#(TAdd#(p, 1)) fp;
   method Bit#(8) kval;
endinterface

(* synthesize *)
module mkMulDivisorOk (MulDivIfc#(a, p)) provisos (Mul#(a, k, p), Add#(1, a__, a));
   method fa = 0;
   method fp = 0;
   method kval = fromInteger(valueOf(k));
endmodule

// Two provisos give k.  Only the divisor of the second one (b) has a proviso
// that makes it at least 1; a can be zero.
interface MulDiv2Ifc#(numeric type a, numeric type p, numeric type b, numeric type q);
   method Bit#(TAdd#(a, 1)) fa;
   method Bit#(TAdd#(p, 1)) fp;
   method Bit#(TAdd#(b, 1)) fb;
   method Bit#(TAdd#(q, 1)) fq;
   method Bit#(8) kval;
endinterface

(* synthesize *)
module mkMulDivisorSecond (MulDiv2Ifc#(a, p, b, q))
   provisos (Mul#(a, k, p), Mul#(b, k, q), Add#(1, b__, b));
   method fa = 0;
   method fp = 0;
   method fb = 0;
   method fq = 0;
   method kval = fromInteger(valueOf(k));
endmodule

(* synthesize *)
module sysMulDivisorOkBSV (Empty);
   MulDivIfc#(4, 12) x <- mkMulDivisorOk;
   MulDivIfc#(1, 7) y <- mkMulDivisorOk;
   MulDiv2Ifc#(0, 0, 2, 6) z <- mkMulDivisorSecond;
   MulDiv2Ifc#(4, 12, 2, 6) u <- mkMulDivisorSecond;
   rule r;
      $display("k=%0d,%0d", x.kval, y.kval);
      $display("second=%0d,%0d", z.kval, u.kval);
      $finish(0);
   endrule
endmodule
