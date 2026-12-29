// The method relations of mkRegTwo and mkRegTwoU, as seen through a
// synthesized wrapper: a calls setA, b calls setB and g calls get.

import RegTwo::*;

interface RegTwoMethods;
   method Action a(Bit#(8) x);
   method Action b(Bit#(8) x);
   method Bit#(8) g;
endinterface

(* synthesize *)
module mkRegTwoMethods(RegTwoMethods);
   RegTwo#(Bit#(8)) r <- mkRegTwo(0);
   method Action a(Bit#(8) x) = r.setA(x);
   method Action b(Bit#(8) x) = r.setB(x);
   method g = r.get;
endmodule

(* synthesize *)
module mkRegTwoUMethods(RegTwoMethods);
   RegTwo#(Bit#(8)) r <- mkRegTwoU;
   method Action a(Bit#(8) x) = r.setA(x);
   method Action b(Bit#(8) x) = r.setB(x);
   method g = r.get;
endmodule
