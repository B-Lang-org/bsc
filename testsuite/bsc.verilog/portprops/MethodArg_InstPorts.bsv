// A method argument which is connected, through a wire, to argument
// ports of imported modules.  The props of the method's port are the
// join of the props of all of those ports, and a parent module uses
// the props of the method's port.

import "BVI" RegPort =
module mkMethodArg_InstPorts_Reg #(Bit#(16) b) ();
   port (* reg *) D = b;
endmodule

import "BVI" UnusedPort =
module mkMethodArg_InstPorts_Unused #(Bit#(16) b) ();
   port (* unused *) D = b;
endmodule

interface Ifc;
   (* always_ready, always_enabled *)
   method Action m(Bit#(16) b);
endinterface

// registered in one instance and unused in a later one
(* synthesize *)
module mkMethodArg_InstPorts_Sub (Ifc);
   Wire#(Bit#(16)) w <- mkBypassWire;
   Empty i1 <- mkMethodArg_InstPorts_Reg(w);
   Empty i2 <- mkMethodArg_InstPorts_Unused(w);

   method Action m(b);
      w <= b;
   endmethod
endmodule

// a module argument which is connected to that method argument
(* synthesize *)
module sysMethodArg_InstPorts #(Bit#(16) b) ();
   Ifc s <- mkMethodArg_InstPorts_Sub;

   rule r;
      s.m(b);
   endrule
endmodule
