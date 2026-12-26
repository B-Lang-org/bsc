// A module argument which is connected to more than one argument port
// of imported modules.  The props of the argument are the join of the
// props of all of those ports, whatever the order of the instantiations.

import "BVI" RegPort =
module mkInputArg_InstPorts_Reg #(Bit#(16) b) ();
   port (* reg *) D = b;
endmodule

import "BVI" UnusedPort =
module mkInputArg_InstPorts_Unused #(Bit#(16) b) ();
   port (* unused *) D = b;
endmodule

import "BVI" PlainPort =
module mkInputArg_InstPorts_Plain #(Bit#(16) b) ();
   port D = b;
endmodule

import "BVI" PlainAndRegPort =
module mkInputArg_InstPorts_PlainAndReg #(Bit#(16) b) ();
   port D1 = b;
   port (* reg *) D2 = b;
endmodule

// registered in one instance and unused in a later one
(* synthesize *)
module sysInputArg_InstPorts_RegUnused #(Bit#(16) b) ();
   Empty i1 <- mkInputArg_InstPorts_Reg(b);
   Empty i2 <- mkInputArg_InstPorts_Unused(b);
endmodule

// unused in one instance and registered in a later one
(* synthesize *)
module sysInputArg_InstPorts_UnusedReg #(Bit#(16) b) ();
   Empty i1 <- mkInputArg_InstPorts_Unused(b);
   Empty i2 <- mkInputArg_InstPorts_Reg(b);
endmodule

// registered in one instance and not registered in a later one
(* synthesize *)
module sysInputArg_InstPorts_RegPlain #(Bit#(16) b) ();
   Empty i1 <- mkInputArg_InstPorts_Reg(b);
   Empty i2 <- mkInputArg_InstPorts_Plain(b);
endmodule

// not registered in one instance and registered in a later one
(* synthesize *)
module sysInputArg_InstPorts_PlainReg #(Bit#(16) b) ();
   Empty i1 <- mkInputArg_InstPorts_Plain(b);
   Empty i2 <- mkInputArg_InstPorts_Reg(b);
endmodule

// two ports of one instance, of which only the second is registered
(* synthesize *)
module sysInputArg_InstPorts_OneInst #(Bit#(16) b) ();
   Empty i1 <- mkInputArg_InstPorts_PlainAndReg(b);
endmodule
