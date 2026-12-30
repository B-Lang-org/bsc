// The options attribute of a module cannot take the .ba away from an
// -elab-only compile (S0101)

(* synthesize, options="-no-elab" *)
module mkEAttrNoElab(Reg#(Bit#(8)));
   Reg#(Bit#(8)) rg <- mkReg(0);
   return rg;
endmodule
