import InoutStub::*;

// An inout port passed up from a submodule under the same name

interface InoutPassUp;
   method Inout#(Int#(5)) foo;
endinterface

(* synthesize *)
module mkInoutPassUpSub(InoutPassUp);
   InoutSrcStub s <- mkInoutStubSrc1;
   method foo = s.foo;
endmodule

// The port name is also the formal port name in the instantiation of
// the submodule.  That is a name in the submodule, so the net can
// adopt the port name and the port is plain.
(* synthesize *)
module mkInoutPassUp(InoutPassUp);
   InoutPassUp sub <- mkInoutPassUpSub;
   method foo = sub.foo;
endmodule

// An instance named like the port (x_foo): the net cannot adopt the
// port name, so the port keeps its expression.
interface InoutPassUpNested;
   interface InoutPassUp x;
endinterface

(* synthesize *)
module mkInoutPassUpClash(InoutPassUpNested);
   InoutPassUp x_foo <- mkInoutPassUpSub;
   interface x = x_foo;
endmodule
