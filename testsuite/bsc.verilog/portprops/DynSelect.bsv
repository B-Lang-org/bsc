// A bit selected at a dynamic position is logic (a mux over the bits),
// not a connection: no property passes through it.  A slice at
// constant positions is a connection.

interface DynSelect_Ifc;
   method Bit#(1) fromParam(Bit#(3) i);
   method Bit#(1) fromReg(Bit#(3) i);
   method Bit#(4) fixedSlice;
   method Action  put(Bit#(8) x, Bit#(3) i);
endinterface

(* synthesize *)
module mkDynSelect #(parameter Bit#(8) p) (DynSelect_Ifc);
   Reg#(Bit#(8)) r <- mkReg(0);
   Reg#(Bit#(1)) b <- mkReg(0);

   method Bit#(1) fromParam(Bit#(3) i) = p[i];
   method Bit#(1) fromReg(Bit#(3) i) = r[i];
   method Bit#(4) fixedSlice = r[5:2];

   method Action put(Bit#(8) x, Bit#(3) i);
      b <= x[i];
   endmethod
endmodule
