// Negative tests for symbolic Integer division by zero and non-positive log2
// at one instance of a size-parameterized module.  The Bluesim link rejects
// the instance (G0130):
//   - a divisor of zero: w - 4 at w = 4, mod(12, w) at w = 3
//   - log2 of 0: w % 4 at w = 8
//   - a quotient with a zero divisor that is not part of the value:
//     q * 0, q - q and q == q
//   - log2 of a quotient with a zero divisor: the error of the instance
//     is reported, and not an internal error for the log2 that stays

interface LeafIfc#(numeric type w);
   method Bit#(16) val;
endinterface

(* synthesize *)
module mkDivShift(LeafIfc#(w))
   provisos (Add#(1, _w, w));
   method Bit#(16) val = fromInteger(quot(100, valueOf(w) - 4));
endmodule

(* synthesize *)
module mkQuotMod12(LeafIfc#(w))
   provisos (Add#(1, _w, w));
   method Bit#(16) val = fromInteger(quot(100, mod(12, valueOf(w))));
endmodule

(* synthesize *)
module mkLogMod(LeafIfc#(w))
   provisos (Add#(1, _w, w));
   method Bit#(16) val = fromInteger(log2(valueOf(w) % 4));
endmodule

(* synthesize *)
module mkDivMulZero(LeafIfc#(w))
   provisos (Add#(1, _w, w));
   Integer q = quot(100, valueOf(w) - 4);
   method Bit#(16) val = fromInteger(q * 0) + 3;
endmodule

(* synthesize *)
module mkDivSubSelf(LeafIfc#(w))
   provisos (Add#(1, _w, w));
   Integer q = quot(100, valueOf(w) - 4);
   method Bit#(16) val = fromInteger(q - q) + 3;
endmodule

(* synthesize *)
module mkDivEqSelf(LeafIfc#(w))
   provisos (Add#(1, _w, w));
   Integer q = quot(100, valueOf(w) - 4);
   method Bit#(16) val = (q == q) ? 3 : 2;
endmodule

(* synthesize *)
module mkLogQuot(LeafIfc#(w))
   provisos (Add#(1, _w, w));
   method Bit#(16) val = fromInteger(log2(quot(100, valueOf(w) - 4)));
endmodule

(* synthesize *)
module sysBadDivZero(Empty);
   LeafIfc#(4) bad <- mkDivShift;
   rule r;
      $display("%0d", bad.val);
      $finish(0);
   endrule
endmodule

(* synthesize *)
module sysBadQuotMod12(Empty);
   LeafIfc#(3) bad <- mkQuotMod12;
   rule r;
      $display("%0d", bad.val);
      $finish(0);
   endrule
endmodule

(* synthesize *)
module sysBadLogMod(Empty);
   LeafIfc#(8) bad <- mkLogMod;
   rule r;
      $display("%0d", bad.val);
      $finish(0);
   endrule
endmodule

(* synthesize *)
module sysBadDivMulZero(Empty);
   LeafIfc#(4) bad <- mkDivMulZero;
   rule r;
      $display("%0d", bad.val);
      $finish(0);
   endrule
endmodule

(* synthesize *)
module sysBadDivSubSelf(Empty);
   LeafIfc#(4) bad <- mkDivSubSelf;
   rule r;
      $display("%0d", bad.val);
      $finish(0);
   endrule
endmodule

(* synthesize *)
module sysBadDivEqSelf(Empty);
   LeafIfc#(4) bad <- mkDivEqSelf;
   rule r;
      $display("%0d", bad.val);
      $finish(0);
   endrule
endmodule

(* synthesize *)
module sysBadLogQuot(Empty);
   LeafIfc#(4) bad <- mkLogQuot;
   rule r;
      $display("%0d", bad.val);
      $finish(0);
   endrule
endmodule
