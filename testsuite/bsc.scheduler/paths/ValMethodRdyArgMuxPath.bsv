// Test that value methods (AIDef) sharing a submodule port via a local ADef
// connect their RDY signal to the submodule argument mux (AState.mkEmux uses
// RDY as the mux selector for value methods), so setSel -> getA and getB are
// reported and urgency cycles through getA are rejected with G0030.

interface PassSub;
   method Bit#(8) f(Bit#(8) a);
endinterface

(* synthesize *)
module mkValMethodRdyArgMux_PassSub (PassSub);
   method Bit#(8) f(Bit#(8) a) = a;
endmodule

interface ValMuxIfc;
   method Action setSel(Bool s);
   method Bit#(8) getA();
   method Bit#(8) getB();
endinterface

(* synthesize *)
module mkValMethodRdyArgMux_Sub (ValMuxIfc);
   PassSub sub <- mkValMethodRdyArgMux_PassSub;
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
module sysValMethodRdyArgMuxLoop ();
   ValMuxIfc sub <- mkValMethodRdyArgMux_Sub;
   Reg#(Bit#(8)) x <- mkReg(0);

   (* descending_urgency = "r_reader, r_writer, r_other" *)
   rule r_reader (sub.getA() != 8'h56);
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
