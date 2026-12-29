interface UnsatIfc#(numeric type w);
   method Bit#(w) id(Bit#(w) x);
endinterface

(* synthesize *)
module mkBadUnsat (UnsatIfc#(w)) provisos (Add#(w, 1, w));
   method Bit#(w) id(Bit#(w) x) = x;
endmodule
