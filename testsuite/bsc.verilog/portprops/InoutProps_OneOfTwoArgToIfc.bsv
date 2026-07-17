// Two argument inouts, of which only one is exposed at an interface
// inout: that argument is live and the other one is still unused.

interface Ifc;
  interface Inout#(Bit#(8)) io_ifc;
endinterface

(*synthesize*)
module sysInoutProps_OneOfTwoArgToIfc #(Inout#(Bit#(16)) unused_arg,
                                        Inout#(Bit#(8))  used_arg) (Ifc);
  interface io_ifc = used_arg;
endmodule
