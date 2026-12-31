// An argument inout connected to an inout port of two instances of an
// imported module and also exposed at an interface inout.  The other
// argument is connected to the two instances alone.

interface Ifc;
  interface Inout#(Bit#(32)) io_ifc;
endinterface

import "BVI"
module mkInoutProps_ArgToTwoBVIAndIfc_Sub #(Inout#(Bit#(32)) io_arg) ();
    inout IO = io_arg;
endmodule

(*synthesize*)
module sysInoutProps_ArgToTwoBVIAndIfc #(Inout#(Bit#(32)) io_arg,
                                         Inout#(Bit#(32)) io_int) (Ifc);
  let s1 <- mkInoutProps_ArgToTwoBVIAndIfc_Sub(io_arg);
  let s2 <- mkInoutProps_ArgToTwoBVIAndIfc_Sub(io_arg);
  let s3 <- mkInoutProps_ArgToTwoBVIAndIfc_Sub(io_int);
  let s4 <- mkInoutProps_ArgToTwoBVIAndIfc_Sub(io_int);
  interface io_ifc = io_arg;
endmodule
