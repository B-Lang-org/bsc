// A module argument with the name of a size parameter of the Verilog module
interface PortNameIfc#(numeric type w, numeric type lw);
   method Bit#(lw) logWidth(Bit#(w) x);
endinterface

(* synthesize *)
module mkBadPortNameParam#(Bit#(4) w) (PortNameIfc#(w, lw)) provisos (Log#(w, lw));
   method Bit#(lw) logWidth(Bit#(w) x) = fromInteger(valueOf(lw));
endmodule
