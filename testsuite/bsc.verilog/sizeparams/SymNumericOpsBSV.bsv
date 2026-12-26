// Co-simulation and SAT regressions for symbolic Integer arithmetic and
// hardware comparisons on synthesized size parameters:
//   - Integer div, mod, quot, rem across all sign combinations (pos/neg) and
//     concrete/symbolic/wide (>64-bit) target widths
//   - Integer min, max, abs, signum, compare, small exponents, and INT64_MIN
//   - Runtime hardware Integer comparisons (==, /=, <, <=, >, >=) in Bool
//     methods, hardware muxes, conditional Actions, $display strings,
//     register init parameters, and SAT-disjoint rule guards (0 G0010 in Yices & STP)
//   - Guarded branches (zero divisor, log2 domain, zero-valued size param)
//   - Dynamic bit select using symbolic Integer expressions (valueOf(a) / 2, abs)

package SymNumericOpsBSV;

interface DivModIfc#(numeric type a, numeric type b);
   method Int#(16) qPP;
   method Int#(16) rPP;
   method Int#(16) dPP;
   method Int#(16) mPP;
   method Int#(16) qNP;
   method Int#(16) rNP;
   method Int#(16) dNP;
   method Int#(16) mNP;
   method Int#(16) qPN;
   method Int#(16) rPN;
   method Int#(16) dPN;
   method Int#(16) mPN;
   method Int#(16) qNN;
   method Int#(16) rNN;
   method Int#(16) dNN;
   method Int#(16) mNN;
   method Int#(16) qSym;
   method Int#(16) rSym;
   method Int#(16) dSym;
   method Int#(16) mSym;
   method Int#(80) dWide;
   method Int#(a)  dSymW;
   method Int#(80) dNegWide;
   method Int#(a)  dNegSymW;
   method Int#(16) divInit;
   method Bit#(1)  midBit(Bit#(a) x);
endinterface

(* synthesize *)
module mkSymDivMod(DivModIfc#(a, b))
   provisos (Add#(4, _a, a), Add#(1, _b, b));
   Integer va = valueOf(a);
   Integer vb = valueOf(b);
   Reg#(Int#(16)) rDivInit <- mkReg(fromInteger(div(va - 11, 3)));
   method Int#(16) qPP  = fromInteger(quot(va, 3));
   method Int#(16) rPP  = fromInteger(rem(va, 3));
   method Int#(16) dPP  = fromInteger(div(va, 3));
   method Int#(16) mPP  = fromInteger(mod(va, 3));
   method Int#(16) qNP  = fromInteger(quot(va - 11, 3));
   method Int#(16) rNP  = fromInteger(rem(va - 11, 3));
   method Int#(16) dNP  = fromInteger(div(va - 11, 3));
   method Int#(16) mNP  = fromInteger(mod(va - 11, 3));
   method Int#(16) qPN  = fromInteger(quot(va, -3));
   method Int#(16) rPN  = fromInteger(rem(va, -3));
   method Int#(16) dPN  = fromInteger(div(va, -3));
   method Int#(16) mPN  = fromInteger(mod(va, -3));
   method Int#(16) qNN  = fromInteger(quot(va - 11, vb - 6));
   method Int#(16) rNN  = fromInteger(rem(va - 11, vb - 6));
   method Int#(16) dNN  = fromInteger(div(va - 11, vb - 6));
   method Int#(16) mNN  = fromInteger(mod(va - 11, vb - 6));
   method Int#(16) qSym = fromInteger(quot(va, vb));
   method Int#(16) rSym = fromInteger(rem(va, vb));
   method Int#(16) dSym = fromInteger(div(va, vb));
   method Int#(16) mSym = fromInteger(mod(va, vb));
   method Int#(80) dWide    = fromInteger(div(va - 11, 3));
   method Int#(a)  dSymW    = fromInteger(div(va - 11, 3));
   method Int#(80) dNegWide = fromInteger(div(0 - va, 3));
   method Int#(a)  dNegSymW = fromInteger(div(0 - va, 3));
   method Int#(16) divInit  = rDivInit;
   method Bit#(1)  midBit(Bit#(a) x) = x[va / 2];
endmodule

interface MinMaxCmpIfc#(numeric type a, numeric type b);
   method UInt#(16) getMin;
   method UInt#(16) getMax;
   method UInt#(16) getAbsDiff;
   method Int#(8)   getSignDiff;
   method Ordering  getOrd;
   method Bit#(6)   cmpFlags;
   method Bool      signedLt;
   method Bit#(a)   muxVal(Bit#(a) x);
   method Bit#(8)   ruleAcc;
   method Action    stepAct;
   method Bit#(8)   actAcc;
   method Bit#(16)  cmpInit;
   method Bit#(16)  condInt;
   method Action    armShow;
endinterface

(* synthesize *)
module mkSymMinMaxCmp(MinMaxCmpIfc#(a, b))
   provisos (Add#(1, _a, a), Add#(1, _b, b));
   Integer va = valueOf(a);
   Integer vb = valueOf(b);

   Reg#(Bit#(8))  rAcc     <- mkReg(0);
   Reg#(Bit#(8))  aAcc     <- mkReg(0);
   Reg#(Bit#(16)) rCmpInit <- mkReg(fromInteger((va > 8) ? 10 : 20));
   Reg#(Bool)     doShow   <- mkReg(False);

   // Disjoint rules guarded by runtime Integer comparisons:
   // both Yices and STP must prove these disjoint with 0 G0010 warnings.
   rule rLo (va < 8);
      rAcc <= 8'h11;
   endrule
   rule rHi (va >= 8);
      rAcc <= 8'h22;
   endrule
   rule rShow (doShow);
      $display("sz_%0d=%s", va, (va > 8) ? "wide" : "narrow");
      doShow <= False;
   endrule

   method UInt#(16) getMin      = fromInteger(min(va, vb));
   method UInt#(16) getMax      = fromInteger(max(va, vb));
   method UInt#(16) getAbsDiff  = fromInteger(abs(va - vb));
   method Int#(8)   getSignDiff = fromInteger(signum(va - vb));
   method Ordering  getOrd      = compare(va, vb);
   method Bit#(6)   cmpFlags    = { pack(va == vb), pack(va != vb),
                                    pack(va <  vb), pack(va <= vb),
                                    pack(va >  vb), pack(va >= vb) };
   method Bool      signedLt    = (va - 10) < (vb - 10);
   method Bit#(a)   muxVal(Bit#(a) x) = (va > 8) ? (x + 1) : (x - 1);
   method Bit#(8)   ruleAcc     = rAcc;
   method Action    stepAct;
      if (va >= 8) aAcc <= aAcc + 3;
      else         aAcc <= aAcc + 1;
   endmethod
   method Bit#(8)   actAcc      = aAcc;
   method Bit#(16)  cmpInit     = rCmpInit;
   method Bit#(16)  condInt;
      Integer k = (va > 8) ? 3 : 5;
      return fromInteger(k + 1);
   endmethod
   method Action    armShow if (!doShow);
      doShow <= True;
   endmethod
endmodule

interface ModZeroIfc#(numeric type w);
   method Bool isMult12;
   method Bool isMultNeg4;
endinterface

(* synthesize *)
module mkModZeroCheck(ModZeroIfc#(w))
   provisos (Add#(1, _w, w));
   method Bool isMult12   = (mod(12, valueOf(w)) == 0);
   method Bool isMultNeg4 = (mod(4, 0 - valueOf(w)) == 0);
endmodule

interface EdgeIfc#(numeric type w);
   method Bit#(1)  absBit(Bit#(8) x);
   method Bool     isMin64;
   method Int#(64) halfMin64;
   method Bool     inRange10;
   method Bit#(8)  chunks9;
   method Bit#(8)  chunks24;
   method Bit#(8)  safeQuot;
   method Bit#(8)  safeLog;
   method UInt#(8) safeUInt;
   method Bit#(8)  safeStmt;
   method Bool     sharedCell;
   method Bit#(32) sq;
   method Bit#(32) cubeM1;
   method Bit#(8)  onePow;
   method Int#(16) nestedDiv;
endinterface

(* synthesize *)
module mkSymNumEdge(EdgeIfc#(w));
   Integer vw = valueOf(w);
   Integer n  = vw - 4;
   Integer qStmt = 0;
   if (n != 0) qStmt = quot(100, n);
   Bool b = (vw < 2);

   function Bool matchK(Integer k);
      if (k == 0) return False;
      else return (vw == k) ? True : matchK(k - 1);
   endfunction

   Integer n9 = 0;
   for (Integer i = 0; i < 9; i = i + 1)
      if (vw > 4 * i) n9 = n9 + 1;

   Integer n24 = 0;
   for (Integer i = 0; i < 24; i = i + 1)
      n24 = n24 + ((vw > 4 * i) ? 1 : 0);

   Reg#(Int#(16)) rNested <- mkReg(fromInteger(
      div(div(div(div(div(vw - 100, 3), 3), 3), 3), 3)));

   method Bit#(1)  absBit(Bit#(8) x) = x[abs(vw - 7)];
   method Bool     isMin64    = (vw - 9223372036854775813) == -9223372036854775808;
   method Int#(64) halfMin64  = fromInteger(quot(vw - 9223372036854775813, 2));
   method Bool     inRange10  = matchK(10);
   method Bit#(8)  chunks9    = fromInteger(n9);
   method Bit#(8)  chunks24   = fromInteger(n24);
   method Bit#(8)  safeQuot   = fromInteger((vw == 1) ? 0 : quot(8, vw - 1));
   method Bit#(8)  safeLog    = fromInteger((n >= 1) ? log2(n) : 0);
   method UInt#(8) safeUInt   = (n >= 0) ? fromInteger(n) : 0;
   method Bit#(8)  safeStmt   = fromInteger(qStmt);
   method Bool     sharedCell = (vw == 0) ? b : !b;
   method Bit#(32) sq         = fromInteger(vw ** 2);
   method Bit#(32) cubeM1     = fromInteger((vw - 1) ** 3);
   method Bit#(8)  onePow     = fromInteger(1 ** vw);
   method Int#(16) nestedDiv  = rNested;
endmodule

interface IntMinDivIfc#(numeric type a, numeric type b);
   method Int#(64) get();
endinterface

(* synthesize *)
module mkIntMinDiv(IntMinDivIfc#(a, b));
   Integer num = valueOf(a) - 9223372036854775808;
   Integer den = valueOf(b) - 1;
   method Int#(64) get() = fromInteger(num / den);
endmodule

interface DeepAltIfc#(numeric type a, numeric type b, numeric type c);
   method Bit#(32) val;
endinterface

(* synthesize *)
module mkDeepAltMinMax(DeepAltIfc#(a, b, c));
   Integer va = valueOf(a);
   Integer vb = valueOf(b);
   Integer vc = valueOf(c);
   Integer x = va;
   for (Integer i = 0; i < 6; i = i + 1) begin
      x = max(x + 1, vb);
      x = min(x + 1, vc);
   end
   method Bit#(32) val = fromInteger(x);
endmodule

interface LogSignedDivIfc#(numeric type w);
   method Bit#(32) logSigned;
   method Bit#(8)  satDiff;
endinterface

(* synthesize *)
module mkLogAndSatDiff(LogSignedDivIfc#(w))
   provisos (Add#(1, _w, w));
   Reg#(Bit#(8)) rg <- mkReg(0);
   // Canonicalized linear comparison (w - 4 < 0 vs w >= 4): 0 G0010 in Yices & STP.
   rule r1 (valueOf(w) - 4 < 0); rg <= 8'h11; endrule
   rule r2 (valueOf(w) >= 4);    rg <= 8'h22; endrule
   method Bit#(32) logSigned = fromInteger(log2(div(10 - valueOf(w), 2)));
   method Bit#(8)  satDiff   = rg;
endmodule

(* synthesize *)
module sysSymNumericOpsBSV(Empty);
   DivModIfc#(4, 3)   dm4_3  <- mkSymDivMod;
   DivModIfc#(5, 3)   dm5_3  <- mkSymDivMod;
   DivModIfc#(11, 4)  dm11_4 <- mkSymDivMod;
   DivModIfc#(70, 9)  dm70_9 <- mkSymDivMod;

   MinMaxCmpIfc#(4, 10)  mc4_10  <- mkSymMinMaxCmp;
   MinMaxCmpIfc#(10, 10) mc10_10 <- mkSymMinMaxCmp;
   MinMaxCmpIfc#(12, 5)  mc12_5  <- mkSymMinMaxCmp;

   ModZeroIfc#(2) mz2 <- mkModZeroCheck;
   ModZeroIfc#(3) mz3 <- mkModZeroCheck;
   ModZeroIfc#(5) mz5 <- mkModZeroCheck;

   EdgeIfc#(0)   ed0   <- mkSymNumEdge;
   EdgeIfc#(1)   ed1   <- mkSymNumEdge;
   EdgeIfc#(2)   ed2   <- mkSymNumEdge;
   EdgeIfc#(3)   ed3   <- mkSymNumEdge;
   EdgeIfc#(4)   ed4   <- mkSymNumEdge;
   EdgeIfc#(5)   ed5   <- mkSymNumEdge;
   EdgeIfc#(7)   ed7   <- mkSymNumEdge;
   EdgeIfc#(9)   ed9   <- mkSymNumEdge;
   EdgeIfc#(10)  ed10  <- mkSymNumEdge;
   EdgeIfc#(15)  ed15  <- mkSymNumEdge;
   EdgeIfc#(64)  ed64  <- mkSymNumEdge;
   EdgeIfc#(400) ed400 <- mkSymNumEdge;

   IntMinDivIfc#(0, 3) im1 <- mkIntMinDiv;
   IntMinDivIfc#(1, 0) im2 <- mkIntMinDiv;
   DeepAltIfc#(2, 10, 8) da <- mkDeepAltMinMax;
   LogSignedDivIfc#(2) lsd2 <- mkLogAndSatDiff;
   LogSignedDivIfc#(4) lsd4 <- mkLogAndSatDiff;

   Reg#(Bit#(3)) step <- mkReg(0);

   rule s0 (step == 0);
      mc4_10.stepAct;
      mc10_10.stepAct;
      mc12_5.stepAct;
      step <= 1;
   endrule

   rule s1 (step == 1);
      $display("dm4_3 pp=%0d,%0d,%0d,%0d np=%0d,%0d,%0d,%0d pn=%0d,%0d,%0d,%0d nn=%0d,%0d,%0d,%0d sym=%0d,%0d,%0d,%0d w=%0d,%0d init=%0d mb=%b",
               dm4_3.qPP, dm4_3.rPP, dm4_3.dPP, dm4_3.mPP,
               dm4_3.qNP, dm4_3.rNP, dm4_3.dNP, dm4_3.mNP,
               dm4_3.qPN, dm4_3.rPN, dm4_3.dPN, dm4_3.mPN,
               dm4_3.qNN, dm4_3.rNN, dm4_3.dNN, dm4_3.mNN,
               dm4_3.qSym, dm4_3.rSym, dm4_3.dSym, dm4_3.mSym,
               dm4_3.dWide, dm4_3.dSymW, dm4_3.divInit, dm4_3.midBit(4'b0100));
      $display("dm5_3 np=%0d,%0d,%0d,%0d pn=%0d,%0d,%0d,%0d nn=%0d,%0d,%0d,%0d",
               dm5_3.qNP, dm5_3.rNP, dm5_3.dNP, dm5_3.mNP,
               dm5_3.qPN, dm5_3.rPN, dm5_3.dPN, dm5_3.mPN,
               dm5_3.qNN, dm5_3.rNN, dm5_3.dNN, dm5_3.mNN);
      $display("dm11_4 np=%0d,%0d,%0d,%0d nn=%0d,%0d,%0d,%0d sym=%0d,%0d,%0d,%0d",
               dm11_4.qNP, dm11_4.rNP, dm11_4.dNP, dm11_4.mNP,
               dm11_4.qNN, dm11_4.rNN, dm11_4.dNN, dm11_4.mNN,
               dm11_4.qSym, dm11_4.rSym, dm11_4.dSym, dm11_4.mSym);
      $display("dm70_9 pp=%0d,%0d np=%0d,%0d w=%0d,%0d nw=%0d,%0d mb=%b",
               dm70_9.dPP, dm70_9.mPP, dm70_9.dNP, dm70_9.mNP,
               dm70_9.dWide, dm70_9.dSymW, dm70_9.dNegWide, dm70_9.dNegSymW,
               dm70_9.midBit(70'h1 << 35));
      step <= 2;
   endrule

   rule s2 (step == 2);
      $display("mc4_10 mm=%0d,%0d abs=%0d sgn=%0d ord=%0d fl=%b slt=%b mux=%h r=%02h a=%02h ci=%0d ki=%0d",
               mc4_10.getMin, mc4_10.getMax, mc4_10.getAbsDiff, mc4_10.getSignDiff,
               pack(mc4_10.getOrd), mc4_10.cmpFlags, mc4_10.signedLt,
               mc4_10.muxVal(4'h5), mc4_10.ruleAcc, mc4_10.actAcc, mc4_10.cmpInit, mc4_10.condInt);
      $display("mc10_10 mm=%0d,%0d abs=%0d sgn=%0d ord=%0d fl=%b slt=%b mux=%03h r=%02h a=%02h ci=%0d ki=%0d",
               mc10_10.getMin, mc10_10.getMax, mc10_10.getAbsDiff, mc10_10.getSignDiff,
               pack(mc10_10.getOrd), mc10_10.cmpFlags, mc10_10.signedLt,
               mc10_10.muxVal(10'h10), mc10_10.ruleAcc, mc10_10.actAcc, mc10_10.cmpInit, mc10_10.condInt);
      $display("mc12_5 mm=%0d,%0d abs=%0d sgn=%0d ord=%0d fl=%b slt=%b mux=%03h r=%02h a=%02h ci=%0d ki=%0d",
               mc12_5.getMin, mc12_5.getMax, mc12_5.getAbsDiff, mc12_5.getSignDiff,
               pack(mc12_5.getOrd), mc12_5.cmpFlags, mc12_5.signedLt,
               mc12_5.muxVal(12'h20), mc12_5.ruleAcc, mc12_5.actAcc, mc12_5.cmpInit, mc12_5.condInt);
      $display("edge mz=%b,%b %b,%b %b,%b ai=%b,%b sm=%b,%0d %b,%0d im=%0d,%0d",
               mz3.isMult12, mz3.isMultNeg4, mz2.isMult12, mz2.isMultNeg4, mz5.isMult12, mz5.isMultNeg4,
               ed5.absBit(8'h04), ed9.absBit(8'h04),
               ed5.isMin64, ed5.halfMin64, ed7.isMin64, ed7.halfMin64,
               im1.get(), im2.get());
      $display("edge2 fl=%b,%b,%0d,%0d,%0d,%0d gb=%0d,%0d %0d,%0d %0d,%0d %0d,%0d %b,%b,%b misc=%0d %0d,%0d %02h,%02h %0d,%0d,%0d %0d,%0d",
               ed3.inRange10, ed15.inRange10, ed10.chunks9, ed64.chunks9, ed10.chunks24, ed400.chunks24,
               ed1.safeQuot, ed3.safeQuot, ed4.safeLog, ed9.safeLog,
               ed2.safeUInt, ed10.safeUInt, ed4.safeStmt, ed9.safeStmt,
               ed0.sharedCell, ed1.sharedCell, ed2.sharedCell,
               da.val, lsd2.logSigned, lsd4.logSigned, lsd2.satDiff, lsd4.satDiff,
               ed4.sq, ed4.cubeM1, ed4.onePow, ed7.nestedDiv, ed400.nestedDiv);
      mc4_10.armShow;
      step <= 3;
   endrule

   rule s3 (step == 3);
      mc12_5.armShow;
      step <= 4;
   endrule

   rule s4 (step == 4);
      step <= 5;
   endrule

   rule s5 (step == 5);
      $finish(0);
   endrule
endmodule

endpackage
