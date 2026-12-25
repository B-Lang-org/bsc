// One argument inout exposed at two interface inouts.

interface TwoIfc;
  interface Inout#(Bit#(32)) io_a;
  interface Inout#(Bit#(32)) io_b;
endinterface

(*synthesize*)
module sysInoutProps_ArgToTwoIfc #(Inout#(Bit#(32)) io_arg) (TwoIfc);
  interface io_a = io_arg;
  interface io_b = io_arg;
endmodule
