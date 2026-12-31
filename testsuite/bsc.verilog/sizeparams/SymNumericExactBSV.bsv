// Symbolic Integer values in size-parameterized synthesized modules.  Each
// result must equal that of the same module elaborated with concrete sizes:
//   - values and comparisons that need more than 64 bits, and a power of
//     two whose exponent is a size bounded with TMin
//   - Integers chosen by a run-time condition, alone and mixed with a size
//   - an Integer with an implicit condition whose arithmetic cancels
//   - loops with a fixed number of steps and a size test in the body, a
//     helper with such a loop that is used many times, and a value that
//     each step of a loop uses twice
//   - a comparison that holds for every size but is not linear in the size
//   - a chain of signed divisions as the reset value of a register

package SymNumericExactBSV;

import FIFO::*;
import Vector::*;

interface WideIfc#(numeric type w);
   method Int#(64)  halfMin;
   method Bool      mixed;
   method Bool      wrapCmp;
   method UInt#(80) pow8;
   method Bit#(8)   logBig;
   method Bit#(8)   logPow;
   method Bool      powCmp;
endinterface

(* synthesize *)
module mkSymWide(WideIfc#(w));
   Integer vw = valueOf(w);
   method halfMin = fromInteger(quot(vw - 9223372036854775813, 2));
   method mixed   = quot(vw - 10, 2) < 9223372036854775808;
   method wrapCmp = (vw - 9223372036854775808) < 9223372036854775808;
   method pow8    = fromInteger((vw - 1) ** 8);
   method logBig  = fromInteger(log2(vw + 9223372036854775808));
   method logPow  = fromInteger(log2(2 ** valueOf(TMin#(w, 62)) + 1));
   method powCmp  = 2 ** valueOf(TMin#(w, 62)) > 1000;
endmodule

interface SelectIfc#(numeric type w);
   method Bit#(8) logSel(Bool c);
   method Bit#(8) loopSel(Bool c);
   method Bit#(8) powSel(Bool c);
   method Bit#(8) mixSel(Bool c);
   method Bit#(8) nestSel(Bool c);
   method Bit#(8) quotSel(Bool c);
endinterface

(* synthesize *)
module mkSymSelect(SelectIfc#(w));
   Integer vw = valueOf(w);
   method Bit#(8) logSel(Bool c);
      Integer n = c ? 3 : 5;
      return fromInteger(log2(n + 1));
   endmethod
   method Bit#(8) loopSel(Bool c);
      Integer n = c ? 3 : 5;
      Bit#(8) acc = 0;
      for (Integer i = 0; i < n; i = i + 1) acc = acc + 1;
      return acc;
   endmethod
   method Bit#(8) powSel(Bool c) = fromInteger(3 ** (c ? 1 : 2));
   method Bit#(8) mixSel(Bool c) = fromInteger((c ? vw : 4) + 1);
   method Bit#(8) nestSel(Bool c);
      Integer k = c ? vw : 4;
      return fromInteger((vw > 4) ? k * 2 : k + 1);
   endmethod
   method Bit#(8) quotSel(Bool c) = fromInteger(quot(100, c ? vw : 7));
endmodule

interface ImplicitIfc#(numeric type w);
   method Action  put(Bit#(8) x);
   method Bit#(8) cancelSub;
endinterface

(* synthesize *)
module mkSymImplicit(ImplicitIfc#(w));
   FIFO#(Bit#(8)) q <- mkFIFO;
   method Action put(Bit#(8) x);
      q.enq(x);
   endmethod
   // the value does not depend on k, but the method is ready only when q.first is
   method Bit#(8) cancelSub;
      Integer k = (q.first == 0) ? 1 : 2;
      return fromInteger(k - k) + 7;
   endmethod
endmodule

interface LoopIfc#(numeric type w);
   method Bit#(16) sumBelow;
   method Bit#(16) countBelow(Bit#(16) x);
   method Bit#(64) doubled;
   method Bit#(16) parities(Bit#(16) x);
   method Bit#(8)  square;
endinterface

(* synthesize *)
module mkSymLoops(LoopIfc#(w));
   Integer vw = valueOf(w);

   // 300 steps, each under its own comparison with the size
   Integer acc = 0;
   for (Integer i = 0; i < 300; i = i + 1)
      if (vw > 2 * i) acc = acc + i + 1;

   // each step uses the value of the step before twice
   Integer dbl = quot(vw, 3);
   for (Integer i = 0; i < 40; i = i + 1)
      dbl = dbl + dbl;

   // a helper with a loop of 300 steps, used once for each of 16 bits
   function Bit#(1) parityBelow(Bit#(1) x);
      Bit#(1) p = x;
      for (Integer i = 0; i < 300; i = i + 1)
         if (vw > i) p = ~p;
      return p;
   endfunction

   // holds for every size, though the product is not linear in the size
   Reg#(Bit#(8)) rg <- (0 <= vw * vw) ? mkReg(5) : mkReg(9);

   method Bit#(16) sumBelow = fromInteger(acc);
   method Bit#(16) countBelow(Bit#(16) x);
      Bit#(16) n = x;
      for (Integer i = 0; i < 300; i = i + 1)
         if (vw > i) n = n + 1;
      return n;
   endmethod
   method Bit#(64) doubled = fromInteger(dbl);
   method Bit#(16) parities(Bit#(16) x);
      Vector#(16, Bit#(1)) bs = unpack(x);
      return pack(map(parityBelow, bs));
   endmethod
   method Bit#(8)  square = rg;
endmodule

interface ChainIfc#(numeric type w);
   method Int#(16) divChain;
endinterface

(* synthesize *)
module mkSymDivChain(ChainIfc#(w));
   // each step uses the sign and the magnitude of the step before
   Integer x = valueOf(w) - 100000;
   for (Integer i = 0; i < 9; i = i + 1)
      x = div(x, 3);
   Reg#(Int#(16)) rg <- mkReg(fromInteger(x));
   method divChain = rg;
endmodule

(* synthesize *)
module sysSymNumericExactBSV(Empty);
   WideIfc#(0)     wd0   <- mkSymWide;
   WideIfc#(2)     wd2   <- mkSymWide;
   WideIfc#(401)   wd401 <- mkSymWide;
   SelectIfc#(8)   sel8  <- mkSymSelect;
   SelectIfc#(3)   sel3  <- mkSymSelect;
   ImplicitIfc#(8) imp   <- mkSymImplicit;
   LoopIfc#(8)     lp8   <- mkSymLoops;
   LoopIfc#(3)     lp3   <- mkSymLoops;
   LoopIfc#(300)   lp300 <- mkSymLoops;
   ChainIfc#(7)      ch7   <- mkSymDivChain;
   ChainIfc#(200000) chBig <- mkSymDivChain;

   Reg#(Bit#(4)) cyc  <- mkReg(0);
   Reg#(Bool)    seen <- mkReg(False);

   rule tick;
      cyc <= cyc + 1;
      if (cyc == 3) imp.put(1);
      if (cyc == 8) $finish(0);
   endrule

   rule wide (cyc == 0);
      $display("wide0 halfMin=%0d mixed=%b wrapCmp=%b pow8=%h logBig=%0d",
               wd0.halfMin, wd0.mixed, wd0.wrapCmp, wd0.pow8, wd0.logBig);
      $display("wide2 halfMin=%0d mixed=%b wrapCmp=%b pow8=%h logBig=%0d",
               wd2.halfMin, wd2.mixed, wd2.wrapCmp, wd2.pow8, wd2.logBig);
      $display("wide401 halfMin=%0d mixed=%b wrapCmp=%b pow8=%h logBig=%0d",
               wd401.halfMin, wd401.mixed, wd401.wrapCmp, wd401.pow8, wd401.logBig);
      $display("pow logPow=%0d %0d %0d powCmp=%b %b %b",
               wd0.logPow, wd2.logPow, wd401.logPow, wd0.powCmp, wd2.powCmp, wd401.powCmp);
   endrule

   rule selTrue (cyc == 1);
      $display("sel8 T log=%0d loop=%0d pow=%0d mix=%0d nest=%0d quot=%0d",
               sel8.logSel(True), sel8.loopSel(True), sel8.powSel(True),
               sel8.mixSel(True), sel8.nestSel(True), sel8.quotSel(True));
      $display("sel3 T log=%0d loop=%0d pow=%0d mix=%0d nest=%0d quot=%0d",
               sel3.logSel(True), sel3.loopSel(True), sel3.powSel(True),
               sel3.mixSel(True), sel3.nestSel(True), sel3.quotSel(True));
   endrule

   rule selFalse (cyc == 2);
      $display("sel8 F log=%0d loop=%0d pow=%0d mix=%0d nest=%0d quot=%0d",
               sel8.logSel(False), sel8.loopSel(False), sel8.powSel(False),
               sel8.mixSel(False), sel8.nestSel(False), sel8.quotSel(False));
      $display("sel3 F log=%0d loop=%0d pow=%0d mix=%0d nest=%0d quot=%0d",
               sel3.logSel(False), sel3.loopSel(False), sel3.powSel(False),
               sel3.mixSel(False), sel3.nestSel(False), sel3.quotSel(False));
   endrule

   rule look (!seen);
      $display("implicit cancelSub=%0d first read at cycle %0d", imp.cancelSub, cyc);
      seen <= True;
   endrule

   rule loops (cyc == 6);
      $display("loop8 sum=%0d count=%0d dbl=%h par=%h sq=%0d",
               lp8.sumBelow, lp8.countBelow(0), lp8.doubled, lp8.parities(16'h00ff), lp8.square);
      $display("loop3 sum=%0d count=%0d dbl=%h par=%h sq=%0d",
               lp3.sumBelow, lp3.countBelow(0), lp3.doubled, lp3.parities(16'h00ff), lp3.square);
      $display("loop300 sum=%0d count=%0d dbl=%h par=%h sq=%0d",
               lp300.sumBelow, lp300.countBelow(0), lp300.doubled, lp300.parities(16'h00ff), lp300.square);
      $display("chain %0d %0d", ch7.divChain, chBig.divChain);
   endrule
endmodule

endpackage
