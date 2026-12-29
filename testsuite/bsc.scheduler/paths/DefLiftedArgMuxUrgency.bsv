// DefLiftedArgMuxLoop without the urgency attribute that makes a cycle.
// The WILL_FIRE of r2 depends on setSel and selects the argument of sub.f,
// and out reads the result, so the rules that call setSel are made more
// urgent than the rule that reads out.  No urgency warning is expected.

interface PassSub;
   method Bit#(8) f(Bit#(8) a);
endinterface

(* synthesize *)
module mkDefLiftedArgMuxUrgency_Pass (PassSub);
   method Bit#(8) f(Bit#(8) a) = a;
endmodule

interface DefMuxIfc;
   method Action setSel(Bool s);
   method Bit#(8) out();
   method Bit#(8) getRg();
endinterface

(* synthesize *)
module mkDefLiftedArgMuxUrgency_Sub (DefMuxIfc);
   PassSub sub <- mkDefLiftedArgMuxUrgency_Pass;
   Wire#(Bool) sel <- mkDWire(False);
   Wire#(Bit#(8)) w1 <- mkDWire(0);
   Reg#(Bit#(8)) rg <- mkReg(0);
   Reg#(Bool) flag <- mkReg(True);

   rule flip;
      flag <= !flag;
   endrule

   rule r1 (flag);
      w1 <= sub.f(8'hAA) + 8'h01;
   endrule

   rule r2 (sel && !flag);
      rg <= sub.f(8'h55) + 8'h02;
   endrule

   method Action setSel(Bool s);
      sel <= s;
   endmethod

   method Bit#(8) out() = w1;
   method Bit#(8) getRg() = rg;
endmodule

(* synthesize *)
module sysDefLiftedArgMuxUrgency ();
   DefMuxIfc sub <- mkDefLiftedArgMuxUrgency_Sub;
   Reg#(Bit#(8)) x <- mkReg(0);
   Reg#(Bit#(2)) mode <- mkReg(0);
   Reg#(Bit#(4)) cyc <- mkReg(0);

   (* descending_urgency = "r_writer, r_other" *)
   rule r_reader (sub.out() != 8'h56);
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
