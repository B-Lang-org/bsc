// A design that is linked three times in one directory: plainly, then with
// other code generation options and a C++ compile that fails, then with those
// options and a C++ compile that works.
interface RebuildIfc#(numeric type w);
   method Bit#(w) f(Bit#(w) x);
endinterface

(* synthesize *)
module mkRebuild(RebuildIfc#(w));
   Reg#(Bit#(w)) c <- mkReg(0);
   rule tick;
      c <= c + 1;
   endrule
   method f(x) = x + c;
endmodule

(* synthesize *)
module sysSpecRebuildBSV(Empty);
   RebuildIfc#(8) t <- mkRebuild;
   Reg#(Bit#(4)) n <- mkReg(0);
   rule show;
      $display("%d %h", n, t.f(1));
      n <= n + 1;
      if (n == 3) $finish(0);
   endrule
endmodule
