// As APkgProps_EnMux, but the wire's other setter is a rule which can
// never fire, so the method's arm is the only one which survives in
// the data mux.  The mux optimization then connects the method's data
// directly, but it is optional (this test is compiled with
// -no-opt-mux), so the enable is still a selector and must be
// connected by the instantiating module.

interface EnLone_Sub;
   (* always_enabled *)
   method Action tick;
endinterface

(* synthesize *)
module mkAPkgProps_EnLone_Sub (EnLone_Sub);
   Reg#(Bit#(8)) r <- mkReg(0);

   method Action tick;
      r <= r + 1;
   endmethod
endmodule

interface EnLone_Mid;
   method Action go(Bit#(8) x);
   method Bit#(8) out;
endinterface

(* synthesize *)
module mkAPkgProps_EnLone_Mid (EnLone_Mid);
   EnLone_Sub s <- mkAPkgProps_EnLone_Sub;
   RWire#(Bit#(8)) w <- mkRWireSBR;
   PulseWire pw <- mkPulseWire;

   // nothing sends pw, so this rule never fires
   rule never (pw);
      w.wset(8'h22);
   endrule

   method Action go(Bit#(8) x);
      s.tick;
      w.wset(x);
   endmethod

   method out = validValue(w.wget);
endmodule

interface EnLone_Top;
   method Bit#(8) out;
endinterface

(* synthesize *)
module mkAPkgProps_EnLone_Top (EnLone_Top);
   EnLone_Mid m <- mkAPkgProps_EnLone_Mid;
   Reg#(Bit#(8)) k <- mkReg(0);

   rule drive;
      m.go(k);
      k <= k + 1;
   endrule

   method out = m.out;
endmodule

(* synthesize *)
module sysAPkgProps_EnLone (Empty);
   EnLone_Top top <- mkAPkgProps_EnLone_Top;
   Reg#(Bit#(4)) n <- mkReg(0);

   rule show;
      $display("out = %h", top.out);
      n <= n + 1;
      if (n == 4) $finish(0);
   endrule
endmodule
