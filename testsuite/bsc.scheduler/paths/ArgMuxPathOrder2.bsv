// ArgMuxPathOrder with one more identifier in the file.  The function is
// not used.  The path in the error message must be the same.

function Bool unusedFn(Bool subB) = subB;

interface PassSub;
   method Bit#(8) f(Bit#(8) a);
endinterface

(* synthesize *)
module mkArgMuxPathOrder2_Pass (PassSub);
   method Bit#(8) f(Bit#(8) a) = a;
endmodule

(* synthesize *)
module sysArgMuxPathOrder2 ();
   PassSub subA <- mkArgMuxPathOrder2_Pass;
   PassSub subB <- mkArgMuxPathOrder2_Pass;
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
