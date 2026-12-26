// No error: a and b only write c, so they are sequenced (SBR) and both can
// execute in every cycle.  c takes the value of the later method.

interface AESBR;
   (* always_enabled *) method Action a(Bit#(8) v);
   (* always_enabled *) method Action b(Bit#(8) v);
   (* always_ready *)   method Bit#(8) cur;
endinterface

(* synthesize *)
module mkAESBR(AESBR);
   Reg#(Bit#(8)) c <- mkReg(0);

   method Action a(Bit#(8) v);
      c <= v;
   endmethod

   method Action b(Bit#(8) v);
      c <= v + 100;
   endmethod

   method cur = c;
endmodule

(* synthesize *)
module sysAlwaysEnabledSBR();
   AESBR dut <- mkAESBR;
   Reg#(Bit#(8)) cyc <- mkReg(0);
   Reg#(Bit#(8)) arg <- mkReg(10);

   rule call_a;
      dut.a(arg);
   endrule

   rule call_b;
      dut.b(arg);
   endrule

   rule next_arg;
      arg <= arg + 1;
   endrule

   rule show;
      $display("cycle %0d: cur = %0d", cyc, dut.cur);
      cyc <= cyc + 1;
      if (cyc == 4) $finish(0);
   endrule
endmodule
