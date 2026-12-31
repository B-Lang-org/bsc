interface UnderdetIfc#(numeric type w);
   method Bit#(w) id(Bit#(w) x);
endinterface

(* synthesize *)
module mkBadUnderdet (UnderdetIfc#(w)) provisos (Add#(w, a__, b__));
   method Bit#(w) id(Bit#(w) x) = x;
endmodule
