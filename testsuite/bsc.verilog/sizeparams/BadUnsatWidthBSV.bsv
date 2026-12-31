interface UnsatWidthIfc#(numeric type w);
   method Bit#(TSub#(w, 4)) get(Bit#(w) x);
endinterface

(* synthesize *)
module mkBadUnsatWidth (UnsatWidthIfc#(w)) provisos (Add#(4, k, w), Add#(w, m, 4));
   method Bit#(TSub#(w, 4)) get(Bit#(w) x) = truncate(x);
endmodule
