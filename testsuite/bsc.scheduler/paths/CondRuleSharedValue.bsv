// CondActionSharedValue with the conditions as rule predicates.  The
// paths, the schedule and the output are the same as with the conditions
// inside the rule bodies.
interface CondMuxIfc;
   method Action setCond(Bool c);
   method Bit#(8) out();
endinterface

(* synthesize *)
module mkCondRuleSharedValue_Sub (CondMuxIfc);
   Wire#(Bool) condW <- mkDWire(False);
   Wire#(Bit#(8)) bw <- mkBypassWire;
   Reg#(Bit#(8)) k <- mkReg(8'hAA);

   rule r1 (condW);
      bw <= k;
   endrule

   rule r2 (!condW);
      bw <= k;
   endrule

   method Action setCond(Bool c);
      condW <= c;
   endmethod

   method Bit#(8) out() = bw;
endmodule

(* synthesize *)
module sysCondRuleSharedValue ();
   CondMuxIfc sub <- mkCondRuleSharedValue_Sub;
   Reg#(Bit#(8)) x <- mkReg(0);
   Reg#(Bit#(2)) mode <- mkReg(0);
   Reg#(Bit#(4)) cyc <- mkReg(0);

   (* descending_urgency = "r_writer, r_other" *)
   rule r_reader (sub.out() != 8'h55);
      x <= x + 1;
   endrule

   rule r_writer (mode[0] == 0);
      x <= x + 2;
      sub.setCond(True);
   endrule

   rule r_other (mode[1] == 0);
      x <= x + 3;
      sub.setCond(False);
   endrule

   rule step_mode;
      mode <= mode + 1;
   endrule

   rule tick;
      $display("cyc=%0d x=%0d", cyc, x);
      cyc <= cyc + 1;
      if (cyc == 4) $finish(0);
   endrule
endmodule
