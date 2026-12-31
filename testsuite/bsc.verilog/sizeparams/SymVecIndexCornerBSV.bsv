// Corner cases of dynamic select and update with an index of symbolic width:
//   - a row of an Array of Arrays of different lengths, with a constant
//     column index: nothing is written when the row index is out of range
//   - an update at an index that has an implicit condition, overwritten by a
//     later update: the condition does not reach the method
//   - an array with no element, alone, as one arm of a conditional, and as
//     one row beside a longer row
//   - a literal index that reaches the dynamic select and update through an
//     index type whose index is never static

import Vector::*;
import FIFO::*;

// ---------------------------------------------------------------------

interface RaggedStaticIfc#(numeric type w);
   method Action doDyn(Bit#(w) ridx, Bit#(w) j, Bit#(w) k, Bit#(8) v);
   method Action doStatic0(Bit#(w) ridx, Bit#(w) j, Bit#(8) v);
   method Action doStatic00(Bit#(w) ridx, Bit#(8) v);
   method Bit#(24) rd;
endinterface

(* synthesize *)
module mkRaggedStatic(RaggedStaticIfc#(w));
   Reg#(Bit#(8)) rA <- mkReg(0);
   Reg#(Bit#(8)) rB <- mkReg(0);
   Reg#(Bit#(8)) rC <- mkReg(0);

   // rows of length 2 and 4
   function Array#(Array#(Action)) mkRagged();
      Action shortRow[2];
      shortRow[0] = noAction;
      shortRow[1] = noAction;
      Action longRow[4];
      longRow[0] = noAction;
      longRow[1] = noAction;
      longRow[2] = noAction;
      longRow[3] = noAction;
      Array#(Action) ragged[2];
      ragged[0] = shortRow;
      ragged[1] = longRow;
      return ragged;
   endfunction

   method Action doDyn(Bit#(w) ridx, Bit#(w) j, Bit#(w) k, Bit#(8) v);
      let ragged = mkRagged();
      let row = ragged[ridx];
      row[j] = rA._write(v);
      row[k];
   endmethod

   method Action doStatic0(Bit#(w) ridx, Bit#(w) j, Bit#(8) v);
      let ragged = mkRagged();
      let row = ragged[ridx];
      row[j] = rB._write(v);
      row[0];
   endmethod

   method Action doStatic00(Bit#(w) ridx, Bit#(8) v);
      let ragged = mkRagged();
      let row = ragged[ridx];
      row[0] = rC._write(v);
      row[0];
   endmethod

   method rd = { rC, rB, rA };
endmodule

// ---------------------------------------------------------------------

interface EmptyRowIfc#(numeric type w);
   method Action doRow(Bit#(w) ridx, Bit#(w) j, Bit#(8) v);
   method Bit#(8) rd;
endinterface

// A row with no element beside a row of length 4: only row 1 has an element
// to update, so nothing is written for any other row index.
(* synthesize *)
module mkEmptyRow(EmptyRowIfc#(w));
   Reg#(Bit#(8)) rD <- mkReg(0);

   method Action doRow(Bit#(w) ridx, Bit#(w) j, Bit#(8) v);
      Vector#(0, Action) none = nil;
      Action longRow[4];
      for (Integer i = 0; i < 4; i = i + 1)
         longRow[i] = noAction;
      Array#(Action) rows[2];
      rows[0] = vectorToArray(none);
      rows[1] = longRow;
      let row = rows[ridx];
      row[j] = rD._write(v);
      row[j];
   endmethod

   method rd = rD;
endmodule

// ---------------------------------------------------------------------

interface DeadUpdIfc#(numeric type w);
   method Action put(Bit#(w) i);
   method Action drop;
   method Bit#(8) overwritten;
   method Bit#(8) live(Bit#(w) s);
endinterface

(* synthesize *)
module mkDeadUpd(DeadUpdIfc#(w));
   FIFO#(Bit#(w)) idxQ <- mkFIFO;
   Reg#(Vector#(4, Bit#(8))) rv <- mkReg(unpack(32'hD3C2B1A0));

   method Action put(Bit#(w) i);
      idxQ.enq(i);
   endmethod

   method Action drop;
      idxQ.deq;
   endmethod

   // The update at idxQ.first is overwritten, so the method is always ready.
   method Bit#(8) overwritten;
      Vector#(4, Bit#(8)) v = rv;
      v[idxQ.first] = 8'h55;
      v[0] = 8'h99;
      return v[0];
   endmethod

   // Here the result depends on idxQ.first: ready only when the FIFO is not
   // empty, and nothing else in the method needs the FIFO.
   method Bit#(8) live(Bit#(w) s);
      Vector#(4, Bit#(8)) v = rv;
      v[idxQ.first] = 8'h55;
      return v[s];
   endmethod
endmodule

// ---------------------------------------------------------------------

interface EmptyArrIfc#(numeric type w);
   method Bit#(8) get(Bool c, Bit#(w) i);
   method Bit#(8) updGet(Bool c, Bit#(w) u, Bit#(8) x, Bit#(w) i);
   method Bit#(8) getZ(Bit#(w) i);
   method Bit#(8) updZ(Bit#(w) u, Bit#(8) x, Bit#(w) i);
endinterface

(* synthesize *)
module mkEmptyArr(EmptyArrIfc#(w));
   Vector#(0, Bit#(8)) v0 = nil;

   // an array that is empty in one arm of a conditional
   method Bit#(8) get(Bool c, Bit#(w) i);
      Bit#(8) a2[2] = {8'h10, 8'h11};
      Array#(Bit#(8)) t = c ? vectorToArray(v0) : a2;
      return t[i];
   endmethod

   method Bit#(8) updGet(Bool c, Bit#(w) u, Bit#(8) x, Bit#(w) i);
      Bit#(8) a2[2] = {8'h10, 8'h11};
      Array#(Bit#(8)) t = c ? vectorToArray(v0) : a2;
      t[u] = x;
      return t[i];
   endmethod

   // every index is out of range: the value is unspecified
   method Bit#(8) getZ(Bit#(w) i) = v0[i];

   method Bit#(8) updZ(Bit#(w) u, Bit#(8) x, Bit#(w) i);
      Vector#(0, Bit#(8)) t = v0;
      t[u] = x;
      return t[i];
   endmethod
endmodule

// ---------------------------------------------------------------------

// An index type whose index is never static, so that a literal of symbolic
// width reaches the dynamic select and update.  Such a literal means its
// value modulo 2^w: in the instance of width 1 the literal 3 is the index 1.
typedef struct { Bit#(w) v; } DynIdx#(numeric type w) deriving (Eq, Bits);

instance Literal#(DynIdx#(w));
   function DynIdx#(w) fromInteger(Integer n) = DynIdx { v: fromInteger(n) };
   function Bool inLiteralRange(DynIdx#(w) x, Integer n) = True;
endinstance

instance PrimIndex#(DynIdx#(w), w);
   function Bool isStaticIndex(DynIdx#(w) x) = False;
   function Integer toStaticIndex(DynIdx#(w) x) = 0;
   function Bit#(w) toDynamicIndex(DynIdx#(w) x) = x.v;
endinstance

interface LitIdxIfc#(numeric type w);
   method Bit#(8)  sel0;
   method Bit#(32) upd0(Bit#(8) x);
   method Bit#(8)  sel1;
   method Bit#(32) upd1(Bit#(8) x);
   method Bit#(8)  sel3;
   method Bit#(32) upd3(Bit#(8) x);
endinterface

(* synthesize *)
module mkLitIdx(LitIdxIfc#(w));
   Vector#(4, Bit#(8)) v = cons(8'hA0, cons(8'hB1, cons(8'hC2, cons(8'hD3, nil))));

   function Bit#(32) upd(DynIdx#(w) i, Bit#(8) x);
      Vector#(4, Bit#(8)) t = v;
      t[i] = x;
      return pack(t);
   endfunction

   // fromInteger makes the literal without a range test, so that the
   // module also has an instance where the literal 3 does not fit
   DynIdx#(w) i0 = DynIdx { v: fromInteger(0) };
   DynIdx#(w) i1 = DynIdx { v: fromInteger(1) };
   DynIdx#(w) i3 = DynIdx { v: fromInteger(3) };

   method sel0 = v[i0];
   method upd0(x) = upd(i0, x);
   method sel1 = v[i1];
   method upd1(x) = upd(i1, x);
   method sel3 = v[i3];
   method upd3(x) = upd(i3, x);
endmodule

// ---------------------------------------------------------------------

(* synthesize *)
module sysSymVecIndexCornerBSV(Empty);
   RaggedStaticIfc#(2) rag2 <- mkRaggedStatic;
   RaggedStaticIfc#(4) rag4 <- mkRaggedStatic;
   EmptyRowIfc#(2)     er2  <- mkEmptyRow;
   EmptyRowIfc#(3)     er3  <- mkEmptyRow;
   DeadUpdIfc#(2)      du2  <- mkDeadUpd;
   DeadUpdIfc#(5)      du5  <- mkDeadUpd;
   EmptyArrIfc#(2)     ea2  <- mkEmptyArr;
   EmptyArrIfc#(3)     ea3  <- mkEmptyArr;
   LitIdxIfc#(1)       li1  <- mkLitIdx;
   LitIdxIfc#(2)       li2  <- mkLitIdx;
   LitIdxIfc#(3)       li3  <- mkLitIdx;

   Reg#(Bit#(4)) step <- mkReg(0);

   rule count;
      step <= step + 1;
      if (step == 12) $finish(0);
   endrule

   // Row 1 is in range, rows 2 and 3 are not.  Only the writes of step 1
   // and step 5 change a register.
   rule ragged;
      Bit#(2) ridx = case (step) 1: 1; 2: 2; 3: 3; 5: 0; default: 2; endcase;
      Bit#(8) val  = { 4'hA, step };
      rag2.doDyn(ridx, 0, 0, val);
      rag2.doStatic0(ridx, 0, val);
      rag2.doStatic00(ridx, val);
      rag4.doDyn(zeroExtend(ridx), 0, 0, val);
      rag4.doStatic0(zeroExtend(ridx), 0, val);
      rag4.doStatic00(zeroExtend(ridx), val);
      $display("%d rag2=%06h rag4=%06h", step, rag2.rd, rag4.rd);
   endrule

   // Row 1 is the only row with an element: the writes of steps 1, 5 and 9.
   rule emptyRow;
      Bit#(2) ridx = step[1:0];
      Bit#(2) j    = step[3:2];
      Bit#(8) val  = { 4'hE, step };
      er2.doRow(ridx, j, val);
      er3.doRow(zeroExtend(ridx), zeroExtend(j), val);
      $display("%d emptyRow=%02h,%02h", step, er2.rd, er3.rd);
   endrule

   // The FIFOs are empty until step 4 and from step 8.
   rule fill (step == 3);
      du2.put(2);
      du5.put(2);
   endrule
   rule empty (step == 7);
      du2.drop;
      du5.drop;
   endrule
   rule showOverwritten;
      $display("%d overwritten=%02h,%02h", step, du2.overwritten, du5.overwritten);
   endrule
   rule showLive;
      $display("%d live=%02h,%02h", step, du2.live(truncate(step)), du5.live(zeroExtend(step[1:0])));
   endrule

   // Only a selection that is in range has a specified value: the empty
   // arm (c) and the empty vector are compiled, and their values are not
   // shown.
   Reg#(Bit#(8)) sink <- mkReg(0);
   rule emptyArr;
      Bool    c = step[2] == 1;
      Bit#(1) i = step[0];
      Bit#(1) u = step[1];
      let g2  = ea2.get(c, zeroExtend(i));
      let g3  = ea3.get(c, zeroExtend(i));
      let ug2 = ea2.updGet(c, zeroExtend(u), 8'h77, zeroExtend(i));
      let ug3 = ea3.updGet(c, zeroExtend(u), 8'h77, zeroExtend(i));
      if (!c)
         $display("%d get=%02h,%02h updGet=%02h,%02h", step, g2, g3, ug2, ug3);
      sink <= g2 ^ g3 ^ ug2 ^ ug3 ^ ea2.getZ(truncate(step))
              ^ ea3.updZ(truncate(step), 8'h66, truncate(step));
   endrule

   rule literal (step == 0);
      $display("lit w1 sel=%02h,%02h,%02h upd=%08h,%08h,%08h",
               li1.sel0, li1.sel1, li1.sel3, li1.upd0(8'h77), li1.upd1(8'h77), li1.upd3(8'h77));
      $display("lit w2 sel=%02h,%02h,%02h upd=%08h,%08h,%08h",
               li2.sel0, li2.sel1, li2.sel3, li2.upd0(8'h77), li2.upd1(8'h77), li2.upd3(8'h77));
      $display("lit w3 sel=%02h,%02h,%02h upd=%08h,%08h,%08h",
               li3.sel0, li3.sel1, li3.sel3, li3.upd0(8'h77), li3.upd1(8'h77), li3.upd3(8'h77));
   endrule
endmodule
