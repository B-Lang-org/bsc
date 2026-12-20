// Co-simulation regression test for zero-width Bit#(0) and void method
// arguments, zero-width method results (value and ActionValue), multi-caller
// muxing, and noinline functions with zero-width arguments and results.

(* noinline *)
function Bit#(5) fnZeroFirst(Bit#(0) z, Bit#(5) x);
   return x + 5'h03;
endfunction

(* noinline *)
function Bit#(5) fnZeroMid(Bit#(5) a, Bit#(0) z, Bit#(4) b);
   return a + zeroExtend(b);
endfunction

(* noinline *)
function Bit#(5) fnVoidFirst(void u, Bit#(5) x);
   return x ^ 5'h0f;
endfunction

(* noinline *)
function Bit#(0) fnZeroRes(Bit#(5) x);
   return 0;
endfunction

interface ZeroWidthIfc;
   method Action putFirst(Bit#(0) z, Bit#(5) x);
   method Action putMid(Bit#(5) a, Bit#(0) z, Bit#(4) b);
   method Action putLast(Bit#(5) a, Bit#(0) z);
   method Action putAllZero(Bit#(0) z1, Bit#(0) z2);
   method Action putVoidFirst(void u, Bit#(5) x);
   method Action putVoidMid(Bit#(5) a, void u, Bit#(4) b);
   method Bit#(5) echoFirst(Bit#(0) z, Bit#(5) x);
   method Bit#(0) getZero(Bit#(5) x);
   method ActionValue#(Bit#(0)) avZero(Bit#(0) z, Bit#(5) x);
   method ActionValue#(Bit#(5)) avFirst(Bit#(0) z, Bit#(5) x);
   method Bit#(5) getR1;
   method Bit#(9) getR2;
   method Bit#(5) getR3;
   method Bit#(4) getZeroCount;
   method Bit#(5) getRVoid1;
   method Bit#(9) getRVoid2;
   method Bit#(5) getRAv;
endinterface

(* synthesize *)
module mkZeroWidthArgsSub(ZeroWidthIfc);
   Reg#(Bit#(5)) r1   <- mkReg(0);
   Reg#(Bit#(9)) r2   <- mkReg(0);
   Reg#(Bit#(5)) r3   <- mkReg(0);
   Reg#(Bit#(4)) zcnt <- mkReg(0);
   Reg#(Bit#(5)) rv1  <- mkReg(0);
   Reg#(Bit#(9)) rv2  <- mkReg(0);
   Reg#(Bit#(5)) rav  <- mkReg(0);

   method Action putFirst(Bit#(0) z, Bit#(5) x);
      r1 <= x;
   endmethod

   method Action putMid(Bit#(5) a, Bit#(0) z, Bit#(4) b);
      r2 <= {a, b};
   endmethod

   method Action putLast(Bit#(5) a, Bit#(0) z);
      r3 <= a;
   endmethod

   method Action putAllZero(Bit#(0) z1, Bit#(0) z2);
      zcnt <= zcnt + 1;
   endmethod

   method Action putVoidFirst(void u, Bit#(5) x);
      rv1 <= x;
   endmethod

   method Action putVoidMid(Bit#(5) a, void u, Bit#(4) b);
      rv2 <= {a, b};
   endmethod

   method Bit#(5) echoFirst(Bit#(0) z, Bit#(5) x);
      return x + 5'h02;
   endmethod

   method Bit#(0) getZero(Bit#(5) x);
      return 0;
   endmethod

   method ActionValue#(Bit#(0)) avZero(Bit#(0) z, Bit#(5) x);
      rav <= x;
      return 0;
   endmethod

   method ActionValue#(Bit#(5)) avFirst(Bit#(0) z, Bit#(5) x);
      rav <= rav + x;
      return x + 5'h01;
   endmethod

   method getR1        = r1;
   method getR2        = r2;
   method getR3        = r3;
   method getZeroCount = zcnt;
   method getRVoid1    = rv1;
   method getRVoid2    = rv2;
   method getRAv       = rav;
endmodule

(* synthesize *)
module sysZeroWidthArgs();
   ZeroWidthIfc sub <- mkZeroWidthArgsSub;
   Reg#(Bit#(3)) step <- mkReg(0);
   Reg#(Bool) flag    <- mkReg(False);

   rule r0 (step == 0);
      sub.putFirst(0, 5'h11);
      sub.putMid(5'h15, 0, 4'h9);
      sub.putLast(5'h1a, 0);
      sub.putAllZero(0, 0);
      sub.putVoidFirst(?, 5'h13);
      sub.putVoidMid(5'h0c, ?, 4'h6);
      let _z <- sub.avZero(0, 5'h0a);
      step <= 1;
   endrule

   rule r1 (step == 1);
      let echo = sub.echoFirst(0, 5'h15);
      let gz   = sub.getZero(5'h07);
      let nf   = fnZeroFirst(0, 5'h11);
      let nm   = fnZeroMid(5'h15, 0, 4'h9);
      let nv   = fnVoidFirst(?, 5'h13);
      let nz   = fnZeroRes(5'h11);
      let av   <- sub.avFirst(0, 5'h05);
      sub.putAllZero(0, 0);
      $display("step1: r1=%02h r2=%03h r3=%02h zcnt=%01h rv1=%02h rv2=%03h rav=%02h",
               sub.getR1, sub.getR2, sub.getR3, sub.getZeroCount,
               sub.getRVoid1, sub.getRVoid2, sub.getRAv);
      $display("step1: echo=%02h gz=%0d avFirst=%02h", echo, gz, av);
      $display("step1: noinline first=%02h mid=%02h void=%02h zres=%0d", nf, nm, nv, nz);
      step <= 2;
   endrule

   // Second caller for putFirst (cross-rule muxing with zero-width first arg)
   // and conditional call to putMid (same-rule merging with zero-width mid arg).
   rule r2 (step == 2);
      sub.putFirst(0, 5'h07);
      if (flag)
         sub.putMid(5'h03, 0, 4'h2);
      else
         sub.putMid(5'h04, 0, 4'h5);
      step <= 3;
   endrule

   rule r3 (step == 3);
      $display("step3: r1=%02h r2=%03h zcnt=%01h rav=%02h",
               sub.getR1, sub.getR2, sub.getZeroCount, sub.getRAv);
      $finish(0);
   endrule
endmodule
