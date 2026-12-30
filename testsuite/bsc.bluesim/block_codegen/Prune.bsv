// Modules for the comparison of the two ways -c generates a module with
// -keep-fires: from its own rules and stubs of the modules below it, or
// (with -trace-sim-full-subtree) from the full hierarchy.
package Prune;

import Clocks::*;

(* noinline *)
function Bit#(8) prune_scramble(Bit#(8) x);
   return (x << 1) ^ 8'h5a;
endfunction

interface PruneSrc;
   method Bit#(8) val;
   method ActionValue#(Bit#(8)) take;
endinterface

(* synthesize *)
module mkPruneSrc(PruneSrc);
   Reg#(Bit#(8)) c <- mkReg(0);
   PulseWire taken <- mkPulseWire;
   rule src_count (!taken);
      c <= c + 1;
   endrule
   method val = c;
   method ActionValue#(Bit#(8)) take;
      taken.send;
      c <= c + 2;
      return c;
   endmethod
endmodule

// The source clock has one rule of this module, the clock-crossing rule of
// the null crossing wire, which runs after the clock edge.
(* synthesize *)
module mkPruneCross#(Clock sClk, Reset sRst)(ReadOnly#(Bit#(8)));
   PruneSrc s <- mkPruneSrc(clocked_by sClk, reset_by sRst);
   Clock dClk <- exposeCurrentClock;
   ReadOnly#(Bit#(8)) x <- mkNullCrossingWire(dClk, s.val,
                                              clocked_by sClk, reset_by sRst);
   Reg#(Bit#(8)) d <- mkReg(0);
   rule sample;
      d <= x;
   endrule
   method _read = d;
endmodule

// The same crossing, with an ordinary rule on the source clock as well.
(* synthesize *)
module mkPruneMixed#(Clock sClk, Reset sRst)(ReadOnly#(Bit#(8)));
   Reg#(Bit#(8)) c <- mkReg(0, clocked_by sClk, reset_by sRst);
   rule mix_count;
      c <= prune_scramble(c) + 3;
   endrule
   Clock dClk <- exposeCurrentClock;
   ReadOnly#(Bit#(8)) x <- mkNullCrossingWire(dClk, c,
                                              clocked_by sClk, reset_by sRst);
   Reg#(Bit#(8)) d <- mkReg(0);
   rule sample;
      d <= x;
   endrule
   method _read = d;
endmodule

interface PruneClk;
   interface Clock clk_out;
endinterface

// A module that passes its clock out.
(* synthesize *)
module mkPruneClkSub(PruneClk);
   Clock c <- exposeCurrentClock;
   interface clk_out = c;
endmodule

// Rules on the module's clock, on a clock that a module below exports and
// on a gated clock, two instances of one module, and an ActionValue method
// call.
(* synthesize *)
module mkPruneClkMid#(parameter Bit#(8) p)(ReadOnly#(Bit#(8)));
   PruneClk sub <- mkPruneClkSub;
   PruneSrc s1 <- mkPruneSrc;
   PruneSrc s2 <- mkPruneSrc;
   Reg#(Bit#(8)) a <- mkReg(0);
   Reg#(Bit#(8)) b <- mkRegU(clocked_by sub.clk_out, reset_by noReset);
   Bool cond = (p + 1) > 3;
   rule r1 (cond);
      let v <- s1.take;
      a <= a + v;
   endrule
   rule r2 (cond);
      b <= s2.val;
   endrule
   GatedClockIfc gc <- mkGatedClockFromCC(True);
   Reg#(Bit#(8)) g <- mkRegU(clocked_by gc.new_clk);
   rule r3;
      g <= a;
   endrule
   rule gate;
      gc.setGateCond(a[0] == 0);
   endrule
   method _read = a;
endmodule

(* synthesize *)
module sysPrune(Empty);
   Clock c2 <- mkAbsoluteClock(3, 14);
   Reset r2 <- mkAsyncResetFromCR(2, c2);
   ReadOnly#(Bit#(8)) m <- mkPruneCross(c2, r2);
   ReadOnly#(Bit#(8)) k <- mkPruneMixed(c2, r2);
   ReadOnly#(Bit#(8)) q <- mkPruneClkMid(5);
   Reg#(Bit#(8)) n <- mkReg(0);
   rule show;
      $display("n=%0d m=%0d k=%0d q=%0d", n, m, k, q);
      n <= n + 1;
      if (n == 12) $finish(0);
   endrule
endmodule

endpackage
