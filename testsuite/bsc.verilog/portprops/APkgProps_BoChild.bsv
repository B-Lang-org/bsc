// The child of APkgProps_BoParent, in its own package: its port
// properties reach the parent only through the .bo file.

interface Bo_Ifc;
   method Action put(Bit#(8) x);
   method Bit#(8) get;
endinterface

(* synthesize *)
module mkAPkgProps_BoChild (Bo_Ifc);
   Reg#(Bit#(8)) r <- mkReg(0);

   method Action put(Bit#(8) x);
      r <= x;
   endmethod

   method get = r;
endmodule
