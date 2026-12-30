// The options attribute of a module cannot set -elab-only (S0100)

(* synthesize, options="-elab-only" *)
module mkEAttr(Reg#(Bit#(8)));
   Reg#(Bit#(8)) rg <- mkReg(0);
   return rg;
endmodule
