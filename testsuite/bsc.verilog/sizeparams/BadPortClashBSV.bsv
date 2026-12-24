interface ClashIfc#(numeric type w);
   method Bit#(w) w(Bit#(w) x);
endinterface

(* synthesize *)
module mkBadPortClash (ClashIfc#(w));
   method Bit#(w) w(Bit#(w) x) = x;
endmodule
