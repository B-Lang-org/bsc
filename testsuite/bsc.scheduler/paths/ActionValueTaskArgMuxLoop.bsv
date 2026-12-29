// SysTaskArgMuxLoop with the call as an argument of a system task that
// returns a value.
interface PassSub;
   method Bit#(8) f(Bit#(8) a);
endinterface

(* synthesize *)
module mkActionValueTaskArgMuxLoop_Pass (PassSub);
   method Bit#(8) f(Bit#(8) a) = a;
endmodule

(* synthesize *)
module sysActionValueTaskArgMuxLoop ();
   PassSub sub <- mkActionValueTaskArgMuxLoop_Pass;
   Reg#(Bool) flag1 <- mkReg(False);
   Reg#(Bool) flag2 <- mkReg(False);
   Wire#(Bit#(8)) w <- mkDWire(0);
   Reg#(Bit#(8)) y <- mkReg(0);

   (* descending_urgency = "r3, r1" *)
   (* mutually_exclusive = "r1, r2" *)
   rule r1 (flag1);
      Bit#(64) s <- $swriteAV("%d", sub.f(0)); $display("%s", s);
      y <= y + 2;
   endrule

   rule r2 (flag2);
      w <= sub.f(2);
   endrule

   rule r3 (w == 0);
      y <= y + 1;
   endrule
endmodule
