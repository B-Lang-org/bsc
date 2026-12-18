package WireTypeMapTwoTypes;

// Bluesim accepts an instance whose name is also the name of the port
// of a method argument (the Verilog backend rejects it with G0027).
// The name then has two types in the wire type map.

interface TwoTypes;
   method Action put(Bit#(4) x);
   method Bit#(8) val;
endinterface

(* synthesize *)
module mkWireTypeMapTwoTypes(TwoTypes);
   RWire#(Bit#(8)) put_x <- mkRWire;
   Reg#(Bit#(8))   acc   <- mkReg(0);

   rule take (put_x.wget matches tagged Valid .v);
      acc <= acc + v;
   endrule

   method Action put(Bit#(4) x);
      put_x.wset(zeroExtend(x) + 8'h30);
   endmethod
   method val = acc;
endmodule

endpackage
