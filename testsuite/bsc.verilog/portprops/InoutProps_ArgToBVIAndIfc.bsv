// An argument inout connected to an inout port of an imported module
// and also exposed at an interface inout.

interface Ifc;
  interface Inout#(Bit#(32)) io_ifc;
endinterface

import "BVI"
module mkInoutProps_ArgToBVIAndIfc_Sub #(Inout#(Bit#(32)) io_arg) ();
    inout IO = io_arg;
endmodule

(*synthesize*)
module sysInoutProps_ArgToBVIAndIfc #(Inout#(Bit#(32)) io_arg) (Ifc);
  let s <- mkInoutProps_ArgToBVIAndIfc_Sub(io_arg);
  interface io_ifc = io_arg;
endmodule
