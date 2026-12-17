// Port names which are also the names of signals that the compiler
// generates: an enable port named like the method's WILL_FIRE signal,
// and a method argument port named like the CAN_FIRE signal of another
// method, whose condition reads the argument through a wire.  One name
// then stands for two signals, so the deduction of properties cannot
// tell them apart (and following the name need not terminate): no
// properties are deduced for these modules.

interface EnRename_Ifc;
   (* enable = "WILL_FIRE_go" *)
   method Action go;
   method Bit#(8) out;
endinterface

(* synthesize *)
module mkAPkgProps_EnRename (EnRename_Ifc);
   Reg#(Bit#(8)) r <- mkReg(0);

   method Action go;
      r <= r + 1;
   endmethod

   method out = r;
endmodule

interface ArgRename_Ifc;
   (* prefix = "" *)
   method Action put((* port = "CAN_FIRE_go" *) Bit#(8) x);
   method Action go;
endinterface

(* synthesize *)
module mkAPkgProps_ArgRename (ArgRename_Ifc);
   RWire#(Bit#(8)) w <- mkRWire;
   Reg#(Bit#(8)) r <- mkReg(0);

   method Action put(Bit#(8) x);
      w.wset(x);
   endmethod

   method Action go if (fromMaybe(0, w.wget) == 3);
      r <= r + 1;
   endmethod
endmodule
