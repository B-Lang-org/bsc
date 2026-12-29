// End-to-end Verilog-2001 and Bluesim specialization co-simulation test for
// pure symbolic-length Vector combinators, 2D nested generate-for, dynamic
// indexing on Reg#(Vector#(n, a)), folds/scans, and symbolic-width bit ops.

import Vector::*;
import FIFO::*;

typedef struct {
   Bit#(8) lo;
   Bit#(8) hi;
} Pair8 deriving (Bits, Eq);

// 1. Pure symbolic-length Vector combinators and piecewise generate-if lowering
interface SymVecOpsIfc#(numeric type n, numeric type w);
   method Vector#(n, Bit#(w)) mapRev(Vector#(n, Bit#(w)) v);
   method Vector#(n, Bit#(w)) rotL(Vector#(n, Bit#(w)) v);
   method Vector#(n, Bit#(w)) rotR(Vector#(n, Bit#(w)) v);
   method Vector#(n, Bit#(w)) sh0(Vector#(n, Bit#(w)) v, Bit#(w) x);
   method Vector#(n, Bit#(w)) shN(Vector#(n, Bit#(w)) v, Bit#(w) x);
   method Vector#(TAdd#(1, n), Bit#(w)) consV(Bit#(w) x, Vector#(n, Bit#(w)) v);
   method Vector#(TAdd#(n, 2), Bit#(w)) appC(Vector#(n, Bit#(w)) v, Vector#(2, Bit#(w)) tail2);
   method Vector#(TAdd#(n, n), Bit#(w)) appSym(Vector#(n, Bit#(w)) a, Vector#(n, Bit#(w)) b);
   method Vector#(n, Bit#(w)) zipAdd(Vector#(n, Bit#(w)) a, Vector#(n, Bit#(w)) b, Bool sel);
   method Bit#(w) headLastXor(Vector#(n, Bit#(w)) v);
   method Vector#(n, Bit#(w)) staticUpd(Vector#(n, Bit#(w)) v, Bit#(w) x);
endinterface

(* synthesize *)
module mkSymVecOps(SymVecOpsIfc#(n, w))
   provisos (Add#(1, _n, n), Add#(1, _w, w));
   method Vector#(n, Bit#(w)) mapRev(Vector#(n, Bit#(w)) v);
      function Bit#(w) addIdx(Tuple2#(Bit#(w), Integer) p) = tpl_1(p) + fromInteger(tpl_2(p));
      let pairs = zip(v, genVector);
      let uz = unzip(pairs);
      return reverse(map(addIdx, zip(tpl_1(uz), tpl_2(uz))));
   endmethod
   method Vector#(n, Bit#(w)) rotL(Vector#(n, Bit#(w)) v) = rotate(v);
   method Vector#(n, Bit#(w)) rotR(Vector#(n, Bit#(w)) v) = rotateR(v);
   method Vector#(n, Bit#(w)) sh0(Vector#(n, Bit#(w)) v, Bit#(w) x) = shiftInAt0(v, x);
   method Vector#(n, Bit#(w)) shN(Vector#(n, Bit#(w)) v, Bit#(w) x) = shiftInAtN(v, x);
   method Vector#(TAdd#(1, n), Bit#(w)) consV(Bit#(w) x, Vector#(n, Bit#(w)) v) = cons(x, v);
   method Vector#(TAdd#(n, 2), Bit#(w)) appC(Vector#(n, Bit#(w)) v, Vector#(2, Bit#(w)) tail2) = append(v, tail2);
   method Vector#(TAdd#(n, n), Bit#(w)) appSym(Vector#(n, Bit#(w)) a, Vector#(n, Bit#(w)) b) = append(a, b);
   method Vector#(n, Bit#(w)) zipAdd(Vector#(n, Bit#(w)) a, Vector#(n, Bit#(w)) b, Bool sel);
      function Bit#(w) f(Bit#(w) x, Bit#(w) y) = x + y;
      return sel ? zipWith(f, a, b) : replicate(fromInteger(valueOf(n)));
   endmethod
   method Bit#(w) headLastXor(Vector#(n, Bit#(w)) v) = head(v) ^ last(v);
   method Vector#(n, Bit#(w)) staticUpd(Vector#(n, Bit#(w)) v, Bit#(w) x);
      Vector#(n, Bit#(w)) v1 = v;
      v1[0] = x;
      v1[valueOf(n) - 1] = x ^ 1;
      return v1;
   endmethod
endmodule

// 2. Dynamic select/update on Reg#(Vector#(n, Bit#(w))) + 0-arg submodule reads in genWith
interface SymVecDynIdxIfc#(numeric type n, numeric type w);
   method Action wr(Bit#(4) idx, Bit#(w) val);
   method Bit#(w) rd(Bit#(4) idx);
   method Action enqBias(Bit#(w) b);
   method ActionValue#(Vector#(n, Bit#(w))) popBiased();
   method Vector#(n, Bit#(w)) readAll();
endinterface

(* synthesize *)
module mkSymVecDynIdx(SymVecDynIdxIfc#(n, w))
   provisos (Add#(1, _n, n), Add#(1, _w, w));
   Reg#(Vector#(n, Bit#(w))) rv <- mkReg(genWith(fromInteger));
   FIFO#(Bit#(w)) biasF <- mkFIFO;

   method Action wr(Bit#(4) idx, Bit#(w) val);
      Vector#(n, Bit#(w)) v = rv;
      v[idx] = val;
      rv <= v;
   endmethod

   method Bit#(w) rd(Bit#(4) idx) = rv[idx];

   method Action enqBias(Bit#(w) b) = biasF.enq(b);

   method ActionValue#(Vector#(n, Bit#(w))) popBiased();
      biasF.deq;
      function Bit#(w) addB(Integer i) = rv[i] + biasF.first;
      return genWith(addB);
   endmethod

   method Vector#(n, Bit#(w)) readAll() = rv;
endmodule

// 3. 2D nested generate-for: transpose and concat
interface SymVec2DIfc#(numeric type m, numeric type n, numeric type w);
   method Vector#(n, Vector#(m, Bit#(w))) tr(Vector#(m, Vector#(n, Bit#(w))) mat);
   method Vector#(TMul#(m, n), Bit#(w)) flat(Vector#(m, Vector#(n, Bit#(w))) mat);
   method Vector#(n, Bit#(w)) takeSlice(Vector#(TAdd#(n, 2), Bit#(w)) v);
endinterface

(* synthesize *)
module mkSymVec2D(SymVec2DIfc#(m, n, w))
   provisos (Add#(1, _m, m), Add#(1, _n, n), Add#(1, _w, w));
   method Vector#(n, Vector#(m, Bit#(w))) tr(Vector#(m, Vector#(n, Bit#(w))) mat) = transpose(mat);
   method Vector#(TMul#(m, n), Bit#(w)) flat(Vector#(m, Vector#(n, Bit#(w))) mat) = concat(mat);
   method Vector#(n, Bit#(w)) takeSlice(Vector#(TAdd#(n, 2), Bit#(w)) v) = takeAt(1, v);
endmodule

// 4. Folds, scans, struct/Maybe/UInt accumulators, any/all/elem/Eq + rule guard
interface SymVecFoldsIfc#(numeric type n);
   method Bit#(8) sumL(Vector#(n, Bit#(8)) v);
   method Bit#(8) subR(Vector#(n, Bit#(8)) v);
   method Bit#(8) maxL1(Vector#(n, Bit#(8)) v);
   method Bit#(8) subR1(Vector#(n, Bit#(8)) v);
   method Bit#(8) xorTree(Vector#(n, Bit#(8)) v);
   method Vector#(TAdd#(1, n), Bit#(8)) scanL(Vector#(n, Bit#(8)) v);
   method Vector#(TAdd#(1, n), Bit#(8)) scanR(Vector#(n, Bit#(8)) v);
   method Pair8 minMax(Vector#(n, Bit#(8)) v);
   method Maybe#(Bit#(8)) firstOdd(Vector#(n, Bit#(8)) v);
   method UInt#(TLog#(TAdd#(1, n))) cntGt2(Vector#(n, Bit#(8)) v);
   method Bool eqCheck(Vector#(n, Bit#(8)) a, Vector#(n, Bit#(8)) b);
   method Bool anyElem(Bit#(8) target, Vector#(n, Bit#(8)) v);
   method Bool allNonZero(Vector#(n, Bit#(8)) v);
   method Action setWatch(Vector#(n, Bit#(8)) v);
   method Bit#(8) matchCount();
endinterface

(* synthesize *)
module mkSymVecFolds(SymVecFoldsIfc#(n))
   provisos (Add#(1, _n, n));
   Reg#(Vector#(n, Bit#(8))) watched <- mkReg(replicate(0));
   Reg#(Bool) armed <- mkReg(False);
   Reg#(Bit#(8)) matchCnt <- mkReg(0);

   // Exercises AGenFor inside a rule predicate (DisjointTest + SAT backend)
   Bool isEq = (watched == genWith(fromInteger));
   rule countEq (armed && isEq);
      matchCnt <= matchCnt + 1;
      armed <= False;
   endrule

   rule disarmNeq (armed && !isEq);
      armed <= False;
   endrule

   method Bit#(8) sumL(Vector#(n, Bit#(8)) v);
      function Bit#(8) add8(Bit#(8) a, Bit#(8) b) = a + b;
      return foldl(add8, 8'h10, v);
   endmethod
   method Bit#(8) subR(Vector#(n, Bit#(8)) v);
      function Bit#(8) f(Bit#(8) x, Bit#(8) acc) = x - acc;
      return foldr(f, 8'h01, v);
   endmethod
   method Bit#(8) maxL1(Vector#(n, Bit#(8)) v);
      function Bit#(8) mx(Bit#(8) a, Bit#(8) b) = (a > b) ? a : b;
      return foldl1(mx, v);
   endmethod
   method Bit#(8) subR1(Vector#(n, Bit#(8)) v);
      function Bit#(8) f(Bit#(8) x, Bit#(8) acc) = x - acc;
      return foldr1(f, v);
   endmethod
   method Bit#(8) xorTree(Vector#(n, Bit#(8)) v);
      function Bit#(8) xr(Bit#(8) a, Bit#(8) b) = a ^ b;
      // fold (a balanced tree) is rejected for a symbolic length, see
      // mkBadFoldTree in BadSymVecLoopBSV.bsv
      return foldl1(xr, v);
   endmethod
   method Vector#(TAdd#(1, n), Bit#(8)) scanL(Vector#(n, Bit#(8)) v);
      function Bit#(8) add8(Bit#(8) a, Bit#(8) b) = a + b;
      return scanl(add8, 8'h05, v);
   endmethod
   method Vector#(TAdd#(1, n), Bit#(8)) scanR(Vector#(n, Bit#(8)) v);
      function Bit#(8) add8(Bit#(8) x, Bit#(8) acc) = x + acc;
      return scanr(add8, 8'h02, v);
   endmethod
   method Pair8 minMax(Vector#(n, Bit#(8)) v);
      function Pair8 upd(Pair8 acc, Bit#(8) x) =
         Pair8 { lo: (x < acc.lo) ? x : acc.lo, hi: (x > acc.hi) ? x : acc.hi };
      return foldl(upd, Pair8 { lo: 8'hFF, hi: 8'h00 }, v);
   endmethod
   method Maybe#(Bit#(8)) firstOdd(Vector#(n, Bit#(8)) v);
      function Bool isOdd(Bit#(8) x) = (x[0] == 1);
      return find(isOdd, v);
   endmethod
   method UInt#(TLog#(TAdd#(1, n))) cntGt2(Vector#(n, Bit#(8)) v);
      function Bool gt2(Bit#(8) x) = (x > 2);
      return countIf(gt2, v);
   endmethod
   method Bool eqCheck(Vector#(n, Bit#(8)) a, Vector#(n, Bit#(8)) b) = (a == b);
   method Bool anyElem(Bit#(8) target, Vector#(n, Bit#(8)) v) = elem(target, v);
   method Bool allNonZero(Vector#(n, Bit#(8)) v);
      function Bool nz(Bit#(8) x) = (x != 0);
      return all(nz, v);
   endmethod
   method Action setWatch(Vector#(n, Bit#(8)) v) if (!armed);
      watched <= v;
      armed <= True;
   endmethod
   method Bit#(8) matchCount() = matchCnt;
endmodule

// 5. Symbolic-width Prelude bit utilities
interface SymBitOpsIfc#(numeric type w);
   method Bit#(w) rev(Bit#(w) x);
   method UInt#(TLog#(TAdd#(1, w))) ones(Bit#(w) x);
   method UInt#(TLog#(TAdd#(1, w))) zlsb(Bit#(w) x);
   method UInt#(TLog#(TAdd#(1, w))) zmsb(Bit#(w) x);
   method Bit#(1) rxor(Bit#(w) x);
   method Bit#(1) rxnor(Bit#(w) x);
   method UInt#(1) urxor(UInt#(w) x);
   method Int#(1) irxor(Int#(w) x);
endinterface

(* synthesize *)
module mkSymBitOps(SymBitOpsIfc#(w))
   provisos (Add#(1, _w, w), Add#(1, _lw, TLog#(TAdd#(1, w))));
   method Bit#(w) rev(Bit#(w) x) = reverseBits(x);
   method UInt#(TLog#(TAdd#(1, w))) ones(Bit#(w) x) = countOnes(x);
   method UInt#(TLog#(TAdd#(1, w))) zlsb(Bit#(w) x) = countZerosLSB(x);
   method UInt#(TLog#(TAdd#(1, w))) zmsb(Bit#(w) x) = countZerosMSB(x);
   method Bit#(1) rxor(Bit#(w) x) = reduceXor(x);
   method Bit#(1) rxnor(Bit#(w) x) = reduceXnor(x);
   method UInt#(1) urxor(UInt#(w) x) = reduceXor(x);
   method Int#(1) irxor(Int#(w) x) = reduceXor(x);
endmodule

(* synthesize *)
module sysSymVecGenForBSV();
   SymVecOpsIfc#(4, 8) ops4 <- mkSymVecOps;
   SymVecOpsIfc#(1, 8) ops1 <- mkSymVecOps;
   SymVecDynIdxIfc#(4, 8) dyn4 <- mkSymVecDynIdx;
   SymVec2DIfc#(2, 3, 8) d2 <- mkSymVec2D;
   SymVecFoldsIfc#(4) fld4 <- mkSymVecFolds;
   SymVecFoldsIfc#(1) fld1 <- mkSymVecFolds;
   SymBitOpsIfc#(1) bo1 <- mkSymBitOps;
   SymBitOpsIfc#(5) bo5 <- mkSymBitOps;
   SymBitOpsIfc#(8) bo8 <- mkSymBitOps;

   Reg#(Bit#(4)) st <- mkReg(0);

   Vector#(4, Bit#(8)) va = cons(8'h10, cons(8'h20, cons(8'h30, cons(8'h40, nil))));
   Vector#(4, Bit#(8)) vb = cons(8'h01, cons(8'h02, cons(8'h03, cons(8'h04, nil))));
   Vector#(2, Bit#(8)) vt2 = cons(8'hEE, cons(8'hFF, nil));
   Vector#(1, Bit#(8)) v1 = cons(8'h77, nil);
   Vector#(2, Vector#(3, Bit#(8))) mat23 =
      cons(cons(8'h01, cons(8'h02, cons(8'h03, nil))),
           cons(cons(8'h04, cons(8'h05, cons(8'h06, nil))), nil));
   Vector#(5, Bit#(8)) v5 = cons(8'hA0, cons(8'hA1, cons(8'hA2, cons(8'hA3, cons(8'hA4, nil)))));
   Vector#(4, Bit#(8)) vf = cons(8'h04, cons(8'h02, cons(8'h07, cons(8'h01, nil))));
   Vector#(4, Bit#(8)) vseq = cons(8'h00, cons(8'h01, cons(8'h02, cons(8'h03, nil))));

   rule s0 (st == 0);
      $display("ops4 mapRev=%08h rotL=%08h rotR=%08h",
               pack(ops4.mapRev(va)), pack(ops4.rotL(va)), pack(ops4.rotR(va)));
      $display("ops4 sh0=%08h shN=%08h cons=%010h",
               pack(ops4.sh0(va, 8'h99)), pack(ops4.shN(va, 8'h88)), pack(ops4.consV(8'hAA, va)));
      $display("ops4 appC=%012h appSym=%016h",
               pack(ops4.appC(va, vt2)), pack(ops4.appSym(va, vb)));
      $display("ops4 zipT=%08h hl=%02h supd=%08h",
               pack(ops4.zipAdd(va, vb, True)),
               ops4.headLastXor(va), pack(ops4.staticUpd(va, 8'hC0)));
      $display("ops1 rotL=%02h sh0=%02h cons=%04h supd=%02h",
               pack(ops1.rotL(v1)), pack(ops1.sh0(v1, 8'h55)),
               pack(ops1.consV(8'h33, v1)), pack(ops1.staticUpd(v1, 8'h44)));
      dyn4.wr(2, 8'hB2);
      dyn4.enqBias(8'h10);
      fld4.setWatch(vseq);
      st <= 1;
   endrule

   rule s1 (st == 1);
      $display("ops4 zipF=%08h", pack(ops4.zipAdd(va, vb, False)));
      // OOB write must be a no-op
      dyn4.wr(9, 8'hFF);
      st <= 2;
   endrule

   rule s2 (st == 2);
      let biased <- dyn4.popBiased;
      $display("dyn4 rd0=%02h all=%08h biased=%08h",
               dyn4.rd(0), pack(dyn4.readAll), pack(biased));
      $display("d2 tr=%012h flat=%012h slice=%06h",
               pack(d2.tr(mat23)), pack(d2.flat(mat23)), pack(d2.takeSlice(v5)));
      st <= 3;
   endrule

   rule s3 (st == 3);
      let mm = fld4.minMax(vf);
      $display("dyn4 rd2=%02h", dyn4.rd(2));
      $display("fld4 sumL=%02h subR=%02h maxL1=%02h subR1=%02h xor=%02h",
               fld4.sumL(vf), fld4.subR(vf), fld4.maxL1(vf), fld4.subR1(vf), fld4.xorTree(vf));
      $display("fld4 scanL=%010h scanR=%010h mm=%02h_%02h",
               pack(fld4.scanL(vf)), pack(fld4.scanR(vf)), mm.lo, mm.hi);
      $display("fld4 odd=%03h cnt=%0d eqT=%0d elemT=%0d allNzT=%0d mc=%0d",
               pack(fld4.firstOdd(vf)), fld4.cntGt2(vf),
               pack(fld4.eqCheck(vf, vf)),
               pack(fld4.anyElem(8'h07, vf)),
               pack(fld4.allNonZero(vf)),
               fld4.matchCount);
      $display("fld1 sumL=%02h maxL1=%02h scanL=%04h scanR=%04h",
               fld1.sumL(v1), fld1.maxL1(v1), pack(fld1.scanL(v1)), pack(fld1.scanR(v1)));
      st <= 4;
   endrule

   rule s4 (st == 4);
      $display("dyn4 rdOob=%02h fld4 eqF=%0d elemF=%0d allNzF=%0d",
               dyn4.rd(7),
               pack(fld4.eqCheck(vf, vseq)),
               pack(fld4.anyElem(8'h09, vf)),
               pack(fld4.allNonZero(vseq)));
      $display("bo1 rev=%0b ones=%0d zlsb=%0d zmsb=%0d rx=%0b/%0b",
               bo1.rev(1'b1), bo1.ones(1'b1), bo1.zlsb(1'b0), bo1.zmsb(1'b1),
               bo1.rxor(1'b1), bo1.rxnor(1'b1));
      $display("bo5 rev=%05b ones=%0d zlsb=%0d zmsb=%0d rx=%0b/%0d/%0d",
               bo5.rev(5'b10110), bo5.ones(5'b10110), bo5.zlsb(5'b01100), bo5.zmsb(5'b00101),
               bo5.rxor(5'b10110), bo5.urxor(5'b10110), pack(bo5.irxor(unpack(5'b10110))));
      $display("bo8 rev=%02h ones=%0d zlsb=%0d zmsb=%0d rx=%0b/%0b",
               bo8.rev(8'hB2), bo8.ones(8'hB2), bo8.zlsb(8'h30), bo8.zmsb(8'h0C),
               bo8.rxor(8'hB2), bo8.rxnor(8'hB2));
      st <= 5;
   endrule

   rule s5 (st == 5);
      $display("bo8 z0=%0d/%0d", bo8.zlsb(8'h00), bo8.zmsb(8'h00));
      $finish(0);
   endrule
endmodule
