// A value method of a submodule has an argument mux only when two calls
// that can share a port have different arguments.  In these modules the
// result of the call in r2 reaches the predicate of r3, and the attribute
// makes r3 more urgent than r1.  That is an urgency cycle only if the
// WILL_FIRE of r1 selects the argument of the method.

interface PassSub;
   method Bit#(8) f(Bit#(8) a);
endinterface

(* synthesize *)
module mkValMethodNoArgMux_Pass (PassSub);
   method Bit#(8) f(Bit#(8) a) = a;
endmodule

// One call: there is no mux.
(* synthesize *)
module sysValMethodNoArgMux_OneCall ();
   PassSub sub <- mkValMethodNoArgMux_Pass;
   Reg#(Bool) flag1 <- mkReg(False);
   Reg#(Bool) flag2 <- mkReg(False);
   Wire#(Bit#(8)) w <- mkDWire(0);
   Reg#(Bit#(8)) y <- mkReg(0);

   (* descending_urgency = "r3, r1" *)
   rule r1 (flag1);
      y <= y + 2;
   endrule

   rule r2 (flag2);
      w <= sub.f(2);
   endrule

   rule r3 (w == 0);
      y <= y + 1;
   endrule
endmodule

// Two calls with the same argument: there is no mux.
(* synthesize *)
module sysValMethodNoArgMux_SameArg ();
   PassSub sub <- mkValMethodNoArgMux_Pass;
   Reg#(Bool) flag1 <- mkReg(False);
   Reg#(Bool) flag2 <- mkReg(False);
   Wire#(Bit#(8)) w <- mkDWire(0);
   Reg#(Bit#(8)) x <- mkReg(0);
   Reg#(Bit#(8)) y <- mkReg(0);

   (* descending_urgency = "r3, r1" *)
   (* mutually_exclusive = "r1, r2" *)
   rule r1 (flag1);
      x <= sub.f(2);
      y <= y + 2;
   endrule

   rule r2 (flag2);
      w <= sub.f(2);
   endrule

   rule r3 (w == 0);
      y <= y + 1;
   endrule
endmodule
