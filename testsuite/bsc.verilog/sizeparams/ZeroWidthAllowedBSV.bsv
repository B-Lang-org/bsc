// KNum allows w = 0 when all hardware widths are >= 1 (e.g. Bit#(TAdd#(w, 1))).
interface ZeroOkIfc#(numeric type w);
   method Bit#(TAdd#(w, 1)) get();
   method Action set(Bit#(TAdd#(w, 1)) v);
endinterface

(* synthesize *)
module mkZeroOk(ZeroOkIfc#(w));
   Reg#(Bit#(TAdd#(w, 1))) r <- mkReg(0);
   method Bit#(TAdd#(w, 1)) get() = r;
   method Action set(Bit#(TAdd#(w, 1)) v);
      r <= v;
   endmethod
endmodule

(* synthesize *)
module sysZeroWidthAllowedBSV(Empty);
   ZeroOkIfc#(0) z0 <- mkZeroOk;
   ZeroOkIfc#(3) z3 <- mkZeroOk;
   Reg#(Bit#(2)) step <- mkReg(0);
   rule r0 (step == 0);
      z0.set(1'b1);
      z3.set(4'ha);
      step <= 1;
   endrule
   rule r1 (step == 1);
      $display("z0=%h z3=%h", z0.get, z3.get);
      $finish(0);
   endrule
endmodule
