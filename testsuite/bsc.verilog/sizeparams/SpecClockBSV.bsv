// A size-parameterized module with a clock and a reset argument, clock
// domain crossings in both directions and a gated clock.
import Clocks::*;

interface ClockSpecIfc#(numeric type w);
   method Action put(Bit#(w) x);
   method Bit#(w) slow;
   method Bit#(w) gated;
endinterface

(* synthesize *)
module mkClockSpec#(Clock c2, Reset r2)(ClockSpecIfc#(w));
   Reg#(Bit#(w)) src <- mkReg(0);
   Reg#(Bit#(w)) toC2 <- mkSyncRegFromCC(0, c2);
   Reg#(Bit#(w)) dst <- mkReg(0, clocked_by c2, reset_by r2);
   Reg#(Bit#(w)) back <- mkSyncRegToCC(0, c2, r2);
   GatedClockIfc g <- mkGatedClockFromCC(True);
   Reg#(Bit#(w)) gcount <- mkRegA(0, clocked_by g.new_clk);
   Reg#(Bit#(4)) phase <- mkReg(0);
   rule step;
      phase <= phase + 1;
      g.setGateCond(phase[1] == 0);
   endrule
   rule forward;
      toC2 <= src;
   endrule
   rule take;
      dst <= toC2 + 1;
   endrule
   rule ret;
      back <= dst;
   endrule
   rule count;
      gcount <= gcount + 1;
   endrule
   method Action put(x);
      src <= x;
   endmethod
   method slow = back;
   method gated = gcount;
endmodule

(* synthesize *)
module sysSpecClockBSV(Empty);
   Clock c2 <- mkAbsoluteClock(3, 14);
   Reset r2 <- mkAsyncResetFromCR(2, c2);
   ClockSpecIfc#(5)  a <- mkClockSpec(c2, r2);
   ClockSpecIfc#(67) b <- mkClockSpec(c2, r2);
   Reg#(Bit#(8)) n <- mkReg(0);
   rule drive;
      a.put(truncate(n * 3));
      b.put(zeroExtend(n) * 67'h1_0000_0001_0000_0003);
      n <= n + 1;
      $display("%d a %h %h b %h %h", n, a.slow, a.gated, b.slow, b.gated);
      if (n == 40) $finish(0);
   endrule
endmodule
