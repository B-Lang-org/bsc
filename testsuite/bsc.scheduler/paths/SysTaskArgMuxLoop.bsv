// r1 and r2 call a one-ported value method with different arguments, so
// the argument is selected by a WILL_FIRE.  r1 uses its call only as an
// argument of a system task.  The result that r2 reads reaches the
// predicate of r3, so r1 has to be more urgent than r3; the attribute asks
// for the opposite order.
interface PassSub;
   method Bit#(8) f(Bit#(8) a);
endinterface

(* synthesize *)
module mkSysTaskArgMuxLoop_Pass (PassSub);
   method Bit#(8) f(Bit#(8) a) = a;
endmodule

(* synthesize *)
module sysSysTaskArgMuxLoop ();
   PassSub sub <- mkSysTaskArgMuxLoop_Pass;
   Reg#(Bool) flag1 <- mkReg(False);
   Reg#(Bool) flag2 <- mkReg(False);
   Wire#(Bit#(8)) w <- mkDWire(0);
   Reg#(Bit#(8)) y <- mkReg(0);

   (* descending_urgency = "r3, r1" *)
   (* mutually_exclusive = "r1, r2" *)
   rule r1 (flag1);
      $display("r1 %d", sub.f(0));
      y <= y + 2;
   endrule

   rule r2 (flag2);
      w <= sub.f(2);
   endrule

   rule r3 (w == 0);
      y <= y + 1;
   endrule
endmodule
