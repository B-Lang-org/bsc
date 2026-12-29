// Test that closing an urgency cycle through a non-split ACall condition
// argument mux (setCond_c -> out) is rejected with G0030 rather than
// compiling to an oscillating Verilog circuit / Bluesim combsched ICE.

interface CondMuxIfc;
   method Action setCond(Bool c);
   method Bit#(8) out();
endinterface

(* synthesize *)
module mkCondActionArgMuxLoop_Sub (CondMuxIfc);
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
module sysCondActionArgMuxLoop ();
   CondMuxIfc sub <- mkCondActionArgMuxLoop_Sub;
   Reg#(Bit#(8)) x <- mkReg(0);

   (* descending_urgency = "r_reader, r_writer, r_other" *)
   rule r_reader (sub.out() != 8'h55);
      x <= x + 1;
   endrule

   rule r_writer (True);
      x <= x + 2;
      sub.setCond(True);
   endrule

   rule r_other (True);
      x <= x + 3;
      sub.setCond(False);
   endrule
endmodule
