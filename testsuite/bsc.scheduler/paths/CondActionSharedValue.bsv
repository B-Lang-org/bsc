// Two rules write the same value to a wire under opposite conditions, so
// the generated Verilog has no argument mux and the value of out does not
// depend on condW.  The order of execution still does: setCond has to run
// before r1 and r2, and they have to run before out is read.  The path
// from setCond to out records that, so the rules that call setCond are
// made more urgent than the rule that reads out.  Without the path, the
// Verilog result differs and the Bluesim schedule has a cycle.
interface CondMuxIfc;
   method Action setCond(Bool c);
   method Bit#(8) out();
endinterface

(* synthesize *)
module mkCondActionSharedValue_Sub (CondMuxIfc);
   Wire#(Bool) condW <- mkDWire(False);
   Wire#(Bit#(8)) bw <- mkBypassWire;
   Reg#(Bit#(8)) k <- mkReg(8'hAA);

   rule r1;
      if (condW) bw <= k;
   endrule

   rule r2;
      if (!condW) bw <= k;
   endrule

   method Action setCond(Bool c);
      condW <= c;
   endmethod

   method Bit#(8) out() = bw;
endmodule

(* synthesize *)
module sysCondActionSharedValue ();
   CondMuxIfc sub <- mkCondActionSharedValue_Sub;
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
