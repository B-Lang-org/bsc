// A state instance with the name of the size parameter

interface IfcR#(numeric type r);
   method Bit#(r) get;
endinterface

(* synthesize *)
module mkParamInstClash(IfcR#(r));
   Reg#(Bit#(r)) r <- mkReg(0);
   method get = r;
endmodule
