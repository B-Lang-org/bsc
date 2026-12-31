// The proviso does not determine k from the interface parameter w.  The
// message gives the proviso in the syntax of the source file.

interface UnderVarIfc#(numeric type w);
   method Bit#(w) get;
endinterface

(* synthesize *)
module mkBadUnderdetVarBSV (UnderVarIfc#(w)) provisos (Add#(TExp#(k), 1, w));
   method get = 0;
endmodule
