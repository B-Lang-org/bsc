// Widths that are equal only through a proviso that divides: with
// Mul#(k, 2, w), where k is in no port, k is TDiv#(w, 2) and the two halves
// together have the width w.

interface HalvesIfc#(numeric type w);
   method Bit#(w) dup(Bit#(w) x);
   method Bit#(TDiv#(w, 2)) high(Bit#(w) x);
   method Bit#(8) half;
endinterface

(* synthesize *)
module mkHalves (HalvesIfc#(w)) provisos (Mul#(k, 2, w), Div#(w, 2, k));
   method Bit#(w) dup(Bit#(w) x);
      Bit#(k) hi = truncateLSB(x);
      return {hi, hi};
   endmethod
   method Bit#(TDiv#(w, 2)) high(Bit#(w) x);
      Bit#(k) hi = truncateLSB(x);
      return hi;
   endmethod
   method half = fromInteger(valueOf(k));
endmodule

interface TwiceIfc#(numeric type w);
   method Bit#(w) dup(Bit#(w) x);
   method Bit#(TAdd#(w, 1)) wide(Bit#(w) x);
endinterface

(* synthesize *)
module mkTwice (TwiceIfc#(w)) provisos (Mul#(2, k, w), Add#(k, k, w));
   method Bit#(w) dup(Bit#(w) x);
      Bit#(k) lo = truncate(x);
      return {lo, lo};
   endmethod
   method Bit#(TAdd#(w, 1)) wide(Bit#(w) x);
      Bit#(k) lo = truncate(x);
      return {1'b1, lo, lo};
   endmethod
endmodule

(* synthesize *)
module sysProvisoQuotientBSV (Empty);
   HalvesIfc#(6) h6 <- mkHalves;
   HalvesIfc#(16) h16 <- mkHalves;
   TwiceIfc#(8) t8 <- mkTwice;
   rule r;
      $display("dup=%h,%h high=%h,%h half=%0d,%0d",
               h6.dup(6'h2d), h16.dup(16'h12ab), h6.high(6'h2d), h16.high(16'h12ab),
               h6.half, h16.half);
      $display("twice=%h wide=%h", t8.dup(8'h5c), t8.wide(8'h5c));
      $finish(0);
   endrule
endmodule
