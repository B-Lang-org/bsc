// Two argument muxes lie between the WILL_FIRE of r1 and the predicate of
// r3.  The path in the error message goes through the same mux here and
// in ArgMuxPathOrder2.

interface PassSub;
   method Bit#(8) f(Bit#(8) a);
endinterface

(* synthesize *)
module mkArgMuxPathOrder_Pass (PassSub);
   method Bit#(8) f(Bit#(8) a) = a;
endmodule

(* synthesize *)
module sysArgMuxPathOrder ();
   PassSub subA <- mkArgMuxPathOrder_Pass;
   PassSub subB <- mkArgMuxPathOrder_Pass;
   Reg#(Bool) flag <- mkReg(False);
   Wire#(Bit#(8)) w <- mkDWire(0);
   Reg#(Bit#(8)) x <- mkReg(0);
   Reg#(Bit#(8)) y <- mkReg(0);

   (* descending_urgency = "r3, r1" *)
   rule r1 (flag);
      w <= subA.f(1) + subB.f(1);
      y <= y + 2;
   endrule

   rule r2 (!flag);
      x <= subA.f(2) + subB.f(2);
   endrule

   rule r3 (w == 0);
      y <= y + 1;
   endrule
endmodule
