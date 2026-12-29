// Test that AMethCall argument-mux nodes are propagated transitively through
// local ADefs so rule WILL_FIRE signals still connect to PNStateMethodArgMux.
// Before the fix, mkDefLiftedArgMux_Sub reported no combinational paths even
// though setSel drove MUX_sub$f_1__SEL_1 -> sub$f -> out, allowing a parent
// urgency cycle to compile silently.

interface PassSub;
   method Bit#(8) f(Bit#(8) a);
endinterface

(* synthesize *)
module mkDefLiftedArgMux_PassSub (PassSub);
   method Bit#(8) f(Bit#(8) a) = a;
endmodule

interface DefMuxIfc;
   method Action setSel(Bool s);
   method Bit#(8) out();
   method Bit#(8) getRg();
endinterface

(* synthesize *)
module mkDefLiftedArgMux_Sub (DefMuxIfc);
   PassSub sub <- mkDefLiftedArgMux_PassSub;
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
module sysDefLiftedArgMuxLoop ();
   DefMuxIfc sub <- mkDefLiftedArgMux_Sub;
   Reg#(Bit#(8)) x <- mkReg(0);

   (* descending_urgency = "r_reader, r_writer, r_other" *)
   rule r_reader (sub.out() != 8'h56);
      x <= x + 1;
   endrule

   rule r_writer (True);
      x <= x + 2;
      sub.setSel(True);
   endrule

   rule r_other (True);
      x <= x + 3;
      sub.setSel(False);
   endrule
endmodule
