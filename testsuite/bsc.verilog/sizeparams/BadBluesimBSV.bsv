interface PassIfc#(numeric type w);
   method Bit#(w) pass(Bit#(w) x);
endinterface

(* synthesize *)
module mkBadBluesim (PassIfc#(w));
   method Bit#(w) pass(Bit#(w) x) = x;
endmodule
