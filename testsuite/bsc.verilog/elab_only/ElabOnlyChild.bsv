// Child package for the two-package -elab-only test: put does not use
// its argument, so the port put_x is unused

interface EChildIfc;
   method Action put(Bit#(8) x);
   method Bit#(8) get;
endinterface

(* synthesize *)
module mkEChild(EChildIfc);
   Reg#(Bit#(8)) rg <- mkReg(0);
   method Action put(Bit#(8) x);
      rg <= rg + 1;
   endmethod
   method Bit#(8) get = rg;
endmodule
