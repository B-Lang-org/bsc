// Negative tests for symbolic Integer division by zero and non-positive log2:
//   - Compile-time provably-zero divisor (w - w) -> G0059
//   - Bluesim link-time specialization dividing by zero (w - 4 at w = 4,
//     mod(12, w) at w = 3) or taking log2(0) (w % 4 at w = 8) -> G0130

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
