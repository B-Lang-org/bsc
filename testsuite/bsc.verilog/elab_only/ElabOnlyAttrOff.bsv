// The options attribute of a module cannot clear -elab-only (S0100)

(* synthesize, options="-no-elab-only" *)
module mkEAttrOff(Reg#(Bit#(8)));
   Reg#(Bit#(8)) rg <- mkReg(0);
   return rg;
endmodule
