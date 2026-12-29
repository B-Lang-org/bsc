// A method argument that is Bit#(0) at every size, beside arguments of
// symbolic width.  No port becomes empty when the module is specialized.
interface ZeroArgIfc#(numeric type w);
   method Bit#(w) f(Bit#(0) z, Bit#(w) x);
   method Action g(Bit#(w) x, Bit#(0) z, Bit#(w) y);
   method ActionValue#(Bit#(w)) av(Bit#(0) z, Bit#(w) x);
   method Bit#(w) h;
endinterface

(* synthesize *)
module mkZeroArg(ZeroArgIfc#(w));
   Reg#(Bit#(w)) r <- mkReg(0);
   method Bit#(w) f(Bit#(0) z, Bit#(w) x) = x + 1;
   method Action g(Bit#(w) x, Bit#(0) z, Bit#(w) y);
      r <= x ^ y;
   endmethod
   method ActionValue#(Bit#(w)) av(Bit#(0) z, Bit#(w) x);
      r <= r + x;
      return r - x;
   endmethod
   method h = r;
endmodule

(* synthesize *)
module sysSpecZeroArgBSV(Empty);
   ZeroArgIfc#(8) a <- mkZeroArg;
   ZeroArgIfc#(70) b <- mkZeroArg;
   Reg#(Bit#(2)) n <- mkReg(0);
   rule r0 (n == 0);
      a.g(8'h0f, 0, 8'hf1);
      b.g(70'h5, 0, 70'h3);
      n <= 1;
   endrule
   rule r1 (n == 1);
      let x <- a.av(0, 8'h10);
      let y <- b.av(0, 70'h10);
      $display("av=%h %h", x, y);
      n <= 2;
   endrule
   rule r2 (n == 2);
      $display("f=%h %h h=%h %h", a.f(0, 8'h41), b.f(0, 70'h41), a.h, b.h);
      $finish(0);
   endrule
endmodule
