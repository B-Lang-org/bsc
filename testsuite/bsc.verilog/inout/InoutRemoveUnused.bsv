// Test that -remove-unused-modules keeps the instances which are
// connected to an inout of the module (the instances are imported
// modules which have no other ports)

interface Ifc;
   interface Inout#(Bit#(8)) io_ifc;
endinterface

import "BVI" InoutSrc =
module mkInoutSrc (Ifc);
   ifc_inout io_ifc(IO);
endmodule

import "BVI" InoutSink =
module mkInoutSink #(Inout#(Bit#(8)) io) ();
   inout IO = io;
endmodule

import "BVI" InoutThru =
module mkInoutThru #(Inout#(Bit#(8)) io) (Ifc);
   inout IO_ARG = io;
   ifc_inout io_ifc(IO_IFC);
endmodule

// an argument inout which is connected to an instance
(* synthesize *)
module sysInoutRemoveUnused_ArgToInst #(Inout#(Bit#(8)) io_arg) ();
   Empty snk <- mkInoutSink(io_arg);
endmodule

// an argument inout which is connected to an instance, whose interface
// inout is connected to a second instance
(* synthesize *)
module sysInoutRemoveUnused_ArgToInstToInst #(Inout#(Bit#(8)) io_arg) ();
   Ifc thru <- mkInoutThru(io_arg);
   Empty snk <- mkInoutSink(thru.io_ifc);
endmodule

// an inout between two instances which is not connected to the ports
// of the module, so both instances are unused
(* synthesize *)
module sysInoutRemoveUnused_NotConnected ();
   Ifc src <- mkInoutSrc;
   Empty snk <- mkInoutSink(src.io_ifc);
endmodule

// an interface inout which comes from an instance
(* synthesize *)
module sysInoutRemoveUnused_IfcFromInst (Ifc);
   Ifc src <- mkInoutSrc;
   interface io_ifc = src.io_ifc;
endmodule
