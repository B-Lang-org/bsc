// Test that a non-split ACall condition driving an argument mux selector
// (AState.mkEmux builds presel && cond) is tracked in APaths.
// Before the fix, mkCondActionArgMux_Sub reported no combinational paths,
// so sysCondActionArgMuxUrgency arbitrarily chose r_reader > r_writer > r_other,
// forming a combinational inverter loop (wrong output / zero-delay oscillation
// in Verilog, combsched ICE in Bluesim).  With setCond_c -> out tracked, the
// scheduler infers r_writer/r_other > r_reader with zero warnings and both
// Verilog and Bluesim execute atomically.

interface CondMuxIfc;
   method Action setCond(Bool c);
   method Bit#(8) out();
endinterface

(* synthesize *)
module mkCondActionArgMux_Sub (CondMuxIfc);
   Wire#(Bool) condW <- mkDWire(False);
   Wire#(Bit#(8)) bw <- mkBypassWire;

   rule r1;
      if (condW) bw <= 8'hAA;
   endrule

   rule r2;
      if (!condW) bw <= 8'h55;
   endrule

   method Action setCond(Bool c);
      condW <= c;
   endmethod

   method Bit#(8) out() = bw;
endmodule

(* synthesize *)
module sysCondActionArgMuxUrgency ();
   CondMuxIfc sub <- mkCondActionArgMux_Sub;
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
