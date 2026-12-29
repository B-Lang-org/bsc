// The answer of the comparison depends on the value of the size parameter,
// so the comparison has no value when the module is compiled.
interface CmpIfc#(numeric type w);
   method Bit#(w) val;
   method Bit#(8) tag;
endinterface

(* synthesize *)
module mkBadUndecidedCmp (CmpIfc#(w)) provisos (Mul#(1073741824, w, p));
   method val = 0;
   method tag = (valueOf(w) < 4) ? 8'hAA : 8'h55;
endmodule
