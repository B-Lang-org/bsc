// Comparisons of sizes that have one answer for every value of the size
// parameter that the provisos allow.  The values and the intermediate
// results do not all fit in 32 bits.  The expected output is the output of
// the same design with the modules inlined.

interface RangeIfc#(numeric type w);
   method Bit#(w) val;
   method Bit#(8) tag;
endinterface

// 2^w is at least 2^32
(* synthesize *)
module mkRangeExp (RangeIfc#(w)) provisos (Add#(32, k, w));
   method val = 0;
   method tag = (valueOf(TExp#(w)) == 3) ? 8'hAA : 8'h55;
endmodule

// w * 2^32 is more than 2^16 for every w of at least 1
(* synthesize *)
module mkRangeBig (RangeIfc#(w)) provisos (Add#(1, a__, w));
   Integer big = valueOf(w) * 65536 * 65536;
   method val = 0;
   method tag = (big <= 65536) ? 8'hAA : 8'h55;
endmodule

// 2^30 * w is more than w for every w of at least 1
(* synthesize *)
module mkRangeMul (RangeIfc#(w)) provisos (Mul#(1073741824, w, p), Add#(1, a__, w));
   method val = 0;
   method tag = (valueOf(p) > valueOf(w)) ? 8'hAA : 8'h55;
endmodule

// log2 (2^w + 1) is w + 1
(* synthesize *)
module mkRangeLog (RangeIfc#(w)) provisos (Add#(1, a__, w), Add#(w, b__, 100));
   method val = 0;
   method tag = (valueOf(TLog#(TAdd#(TExp#(w), 1))) > valueOf(w)) ? 8'hAA : 8'h55;
endmodule

// w - 4 is not negative when w is at least 4
(* synthesize *)
module mkRangeSubLo (RangeIfc#(w)) provisos (Add#(4, k, w));
   method val = 0;
   method tag = ((valueOf(w) - 4) < 0) ? 8'hAA : 8'h55;
endmodule

// 4 - w is not negative when w is at most 4
(* synthesize *)
module mkRangeSubHi (RangeIfc#(w)) provisos (Add#(w, k, 4), Add#(1, a__, w));
   method val = 0;
   method tag = (2 <= (4 - valueOf(w)) * 2 + 2) ? 8'hAA : 8'h55;
endmodule

// 2^w is more than 2^32 when w is at least 40
(* synthesize *)
module mkRangeWide (RangeIfc#(w)) provisos (Add#(40, k, w));
   method val = 0;
   method tag = (valueOf(TExp#(w)) > 4294967296) ? 8'hAA : 8'h55;
endmodule

(* synthesize *)
module sysSolverRangeBSV (Empty);
   RangeIfc#(40) e40  <- mkRangeExp;
   RangeIfc#(1)  b1   <- mkRangeBig;
   RangeIfc#(8)  b8   <- mkRangeBig;
   RangeIfc#(2)  m2   <- mkRangeMul;
   RangeIfc#(8)  l8   <- mkRangeLog;
   RangeIfc#(31) l31  <- mkRangeLog;
   RangeIfc#(4)  sl4  <- mkRangeSubLo;
   RangeIfc#(10) sl10 <- mkRangeSubLo;
   RangeIfc#(2)  sh2  <- mkRangeSubHi;
   RangeIfc#(4)  sh4  <- mkRangeSubHi;
   RangeIfc#(48) w48  <- mkRangeWide;
   rule r;
      $display("exp=%h big=%h,%h mul=%h log=%h,%h", e40.tag, b1.tag, b8.tag, m2.tag, l8.tag, l31.tag);
      $display("sublo=%h,%h subhi=%h,%h wide=%h", sl4.tag, sl10.tag, sh2.tag, sh4.tag, w48.tag);
      $finish(0);
   endrule
endmodule
