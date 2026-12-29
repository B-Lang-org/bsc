interface InstanceArgLoopIfc;
   method Bit#(8) f(Bit#(8) x);
   method Bit#(8) g();
endinterface

// The port argument reaches the result of g without a register.
(* synthesize *)
module mkInstanceArgLoopSub#(Bit#(8) p)(InstanceArgLoopIfc);
   method Bit#(8) f(Bit#(8) x) = x + 1;
   method Bit#(8) g() = p + 2;
endmodule

// A real loop: the port argument is driven from c.g, which depends on it.
(* synthesize *)
module mkInstanceArgLoop(Empty);
   Wire#(Bit#(8)) w <- mkDWire(0);
   InstanceArgLoopIfc c <- mkInstanceArgLoopSub(w);
   rule r;
      w <= c.g;
   endrule
endmodule
