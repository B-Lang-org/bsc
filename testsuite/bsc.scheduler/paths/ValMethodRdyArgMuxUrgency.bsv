// ValMethodRdyArgMuxPath without the urgency attribute that makes a cycle.
// The ready signal of getB selects the argument of sub.f, and getA reads
// the result, so the rules that call setSel are made more urgent than the
// rule that reads getA.  No urgency warning is expected.

interface PassSub;
   method Bit#(8) f(Bit#(8) a);
endinterface

(* synthesize *)
module mkValMethodRdyArgMuxUrgency_Pass (PassSub);
   method Bit#(8) f(Bit#(8) a) = a;
endmodule

interface ValMuxIfc;
   method Action setSel(Bool s);
   method Bit#(8) getA();
   method Bit#(8) getB();
endinterface

(* synthesize *)
module mkValMethodRdyArgMuxUrgency_Sub (ValMuxIfc);
   PassSub sub <- mkValMethodRdyArgMuxUrgency_Pass;
   Wire#(Bool) sel <- mkDWire(False);
   Reg#(Bool) flag <- mkReg(True);

   rule flip;
      flag <= !flag;
   endrule

   method Action setSel(Bool s);
      sel <= s;
   endmethod

   method Bit#(8) getA() if (flag);
      return sub.f(8'hAA) + 8'h01;
   endmethod

   method Bit#(8) getB() if (!flag && sel);
      return sub.f(8'h55) + 8'h02;
   endmethod
endmodule

(* synthesize *)
module sysValMethodRdyArgMuxUrgency ();
   ValMuxIfc sub <- mkValMethodRdyArgMuxUrgency_Sub;
   Reg#(Bit#(8)) x <- mkReg(0);
   Reg#(Bit#(2)) mode <- mkReg(0);
   Reg#(Bit#(4)) cyc <- mkReg(0);

   (* descending_urgency = "r_writer, r_other" *)
   rule r_reader (sub.getA() != 8'h56);
      x <= x + 1;
   endrule

   rule r_writer (mode[0] == 0);
      x <= x + 2;
      sub.setSel(True);
   endrule

   rule r_other (mode[1] == 0);
      x <= x + 3;
      sub.setSel(False);
   endrule

   rule step_mode;
      mode <= mode + 1;
   endrule

   rule tick;
      $display("cyc=%0d x=%0d", cyc, x);
      cyc <= cyc + 1;
      if (cyc == 7) $finish(0);
   endrule
endmodule
