interface ProvisoIfc#(numeric type w);
   method Bit#(TSub#(w, 1)) narrow(Bit#(w) x);
endinterface

(* synthesize *)
module mkBadProviso (ProvisoIfc#(w)) provisos (Add#(1, a__, w));
   method Bit#(TSub#(w, 1)) narrow(Bit#(w) x) = truncate(x);
endmodule
