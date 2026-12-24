interface PolyTypeIfc#(type a);
   method a pass(a x);
endinterface

(* synthesize *)
module mkBadPolyType (PolyTypeIfc#(a)) provisos (Bits#(a, sa));
   method a pass(a x) = x;
endmodule
