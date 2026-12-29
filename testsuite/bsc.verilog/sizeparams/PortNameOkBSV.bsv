// A module argument may have the name of a numeric type variable that the
// provisos remove from the parameters of the Verilog module.
interface PortNameIfc#(numeric type w, numeric type lw);
   method Bit#(lw) logWidth(Bit#(w) x);
endinterface

(* synthesize *)
module mkPortNameOk#(Bit#(4) lw) (PortNameIfc#(w, lw)) provisos (Log#(w, lw));
   method Bit#(lw) logWidth(Bit#(w) x) = fromInteger(valueOf(lw));
endmodule
