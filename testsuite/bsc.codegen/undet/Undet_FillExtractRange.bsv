// A dynamic index is cut to the bits that can address the value, so an
// index that becomes constant can be past the top bit when the width is not
// a power of 2.  Under -split-undetermined-vals, such an extract is not
// taken apart: the fill keeps the same bit, or the same range, as without
// the flag.

interface FillExtractBit;
   method Bit#(5) out(Bool c, Bit#(5) x, Bit#(1) y);
endinterface

(* synthesize *)
module mkUndet_FillExtractBit(FillExtractBit);
   // the index is cut to 3 bits, which are 3'b111: bit 7 of a 5-bit value
   method Bit#(5) out(Bool c, Bit#(5) x, Bit#(1) y);
      Bit#(4) idx = {y, 3'b111};
      return c ? {4'b0001, x[idx]} : {4'b0010, ?};
   endmethod
endmodule

interface FillExtractRange;
   method Bit#(4) out(Bool c, Bit#(3) x, Bit#(1) y);
endinterface

(* synthesize *)
module mkUndet_FillExtractRange(FillExtractRange);
   // the index is cut to 2 bits, which are 2'b00: bits 3 to 0 of a 3-bit value
   method Bit#(4) out(Bool c, Bit#(3) x, Bit#(1) y);
      Bit#(3) idx = {y, 2'b00};
      Bit#(4) r = x[idx + 3 : idx];
      return c ? r : {2'b01, ?};
   endmethod
endmodule
