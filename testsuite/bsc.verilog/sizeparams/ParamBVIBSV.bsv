// A size that was given a bit-vector type keeps that type when it is the
// parameter of an imported Verilog module

interface IfcBVI;
   method Bit#(9) o;
endinterface

import "BVI" ParamLeaf =
module vParamLeaf#(parameter Bit#(8) p)(IfcBVI);
   default_clock no_clock;
   default_reset no_reset;
   parameter P = p;
   method O o();
   schedule o CF o;
endmodule

interface IfcPB#(numeric type w);
   method Bit#(9) o;
   method Bit#(w) inv(Bit#(w) x);
endinterface

(* synthesize *)
module mkParamBVI(IfcPB#(w));
   Bit#(8) p = fromInteger(valueOf(w));
   IfcBVI l <- vParamLeaf(p);
   method o = l.o;
   method inv(x) = ~x;
endmodule
