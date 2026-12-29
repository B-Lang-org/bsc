// Edge-case co-simulation tests for symbolic-width dynamic array select/update:
//   - Out-of-range Action update forwarding guard
//   - Variable-length conditional Array (c ? a2 : a8, c ? a3 : a4) updates
//   - Chained symbolic-width updates (M = 12)
//   - Negative Integer encoded in narrow Bit#(1) index
//   - Branch-guarded symbolic fromInteger(valueOf(a)) index
//   - Dynamically selected 2D table row updates (including OOB row and mixed
//     concrete/symbolic updates)
//   - Ragged 2D Array#(Array#(Action)) per-row bounds checks (dynamic + static)

import Vector::*;

interface OobActIfc#(numeric type w);
   method Action run(Bool useSym, Bit#(3) uConc, Bit#(w) uSym, Bit#(w) s, Bit#(8) val);
   method Bit#(8) peek;
endinterface

(* synthesize *)
module mkOobActionFwd(OobActIfc#(w))
   provisos (Add#(1, _w, w));
   Reg#(Bit#(8)) r <- mkReg(8'h11);

   method Action run(Bool useSym, Bit#(3) uConc, Bit#(w) uSym, Bit#(w) s, Bit#(8) val);
      Vector#(4, Action) a = replicate(noAction);
      if (useSym)
         a[uSym] = r._write(val);
      else
         a[uConc] = r._write(val);
      a[s];
   endmethod

   method Bit#(8) peek = r;
endmodule

interface VarLenArrIfc#(numeric type w);
   method Bit#(8) get(Bool c, Bit#(3) j, Bit#(w) i, Bit#(3) k);
endinterface

(* synthesize *)
module mkVarLenArrUpd(VarLenArrIfc#(w))
   provisos (Add#(1, _w, w));
   method Bit#(8) get(Bool c, Bit#(3) j, Bit#(w) i, Bit#(3) k);
      Bit#(8) a2[2] = {8'h10, 8'h11};
      Bit#(8) a8[8] = {8'h20, 8'h21, 8'h22, 8'h23, 8'h24, 8'h25, 8'h26, 8'h27};
      Array#(Bit#(8)) t = c ? a2 : a8;
      t[j] = 8'hAA;
      t[i] = 8'hBB;
      return t[k];
   endmethod
endmodule

(* synthesize *)
module mkVarLenArr34(VarLenArrIfc#(w));
   method Bit#(8) get(Bool c, Bit#(3) j, Bit#(w) i, Bit#(3) k);
      Bit#(8) a3[3] = {8'h10, 8'h11, 8'h12};
      Bit#(8) a4[4] = {8'h20, 8'h21, 8'h22, 8'h23};
      Array#(Bit#(8)) t = c ? a3 : a4;
      t[j] = 8'hAA;
      t[i] = 8'hBB;
      return t[k];
   endmethod
endmodule

interface Chain12Ifc#(numeric type w);
   method Action apply12(Vector#(12, Bit#(w)) idxs, Bit#(8) base);
   method Vector#(8, Bit#(8)) rdAll;
endinterface

(* synthesize *)
module mkChain12Upd(Chain12Ifc#(w))
   provisos (Add#(1, _w, w));
   Reg#(Vector#(8, Bit#(8))) rv <- mkReg(replicate(8'h00));

   method Action apply12(Vector#(12, Bit#(w)) idxs, Bit#(8) base);
      Vector#(8, Bit#(8)) v = rv;
      for (Integer m = 0; m < 12; m = m + 1)
         v[idxs[m]] = base + fromInteger(m);
      rv <= v;
   endmethod

   method Vector#(8, Bit#(8)) rdAll = rv;
endmodule

interface NegBit1Ifc#(numeric type w);
   method Bit#(8) sel;
endinterface

(* synthesize *)
module mkNegBit1Idx(NegBit1Ifc#(w));
   Vector#(2, Bit#(8)) v = cons(8'hA0, cons(8'hB1, nil));
   Bit#(1) ix = fromInteger(valueOf(w) - 4);
   method Bit#(8) sel = v[ix];
endmodule

interface GuardedSymIdxIfc#(numeric type a, numeric type w);
   method Bit#(8) selGuarded;
endinterface

(* synthesize *)
module mkGuardedSymIdx(GuardedSymIdxIfc#(a, w))
   provisos (Add#(4, _w, w));
   Vector#(4, Bit#(8)) rom = cons(8'h10, cons(8'h20, cons(8'h30, cons(8'h40, nil))));
   Bit#(w) idx = fromInteger(valueOf(a));
   method Bit#(8) selGuarded = (valueOf(a) < 4) ? rom[idx] : 8'hFF;
endmodule

interface DynRowUpdIfc#(numeric type w);
   method Bit#(8) row(Bit#(w) i, Bit#(w) j, Bit#(8) x);
endinterface

(* synthesize *)
module mkDynRowUpd(DynRowUpdIfc#(w))
   provisos (Add#(3, _w, w));
   Vector#(5, Vector#(4, Reg#(Bit#(8)))) m <- replicateM(replicateM(mkReg(0)));
   method Bit#(8) row(Bit#(w) i, Bit#(w) j, Bit#(8) x);
      Vector#(5, Vector#(4, Bit#(8))) tbl = map(readVReg, m);
      Vector#(4, Bit#(8)) r = tbl[i];
      r[j] = x;
      return r[j];
   endmethod
endmodule

interface TableRowMixedIfc#(numeric type w);
   method Action put(Bit#(1) j, Bit#(2) k, Bit#(w) i, Bit#(8) x);
   method Bit#(8) get(Bit#(1) j, Bit#(2) k);
endinterface

(* synthesize *)
module mkTableRowMixedUpd(TableRowMixedIfc#(w));
   Reg#(Vector#(2, Vector#(4, Bit#(8)))) rr <- mkReg(replicate(replicate(0)));
   method Action put(Bit#(1) j, Bit#(2) k, Bit#(w) i, Bit#(8) x);
      Vector#(4, Bit#(8)) v = rr[j];
      v[k] = x;
      v[i] = x + 1;
      rr[j] <= v;
   endmethod
   method Bit#(8) get(Bit#(1) j, Bit#(2) k) = rr[j][k];
endmodule

interface RaggedActIfc#(numeric type w);
   method Action doDyn(Bit#(w) ridx, Bit#(w) j, Bit#(w) k, Bit#(8) v);
   method Action doStatic3(Bit#(w) ridx, Bit#(w) j, Bit#(8) v);
   method Bit#(8) rd();
endinterface

(* synthesize *)
module mkRaggedAct(RaggedActIfc#(w))
   provisos (Add#(1, _w, w));
   Reg#(Bit#(8)) rg <- mkReg(0);

   method Action doDyn(Bit#(w) ridx, Bit#(w) j, Bit#(w) k, Bit#(8) v);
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
      let row = ragged[ridx];
      row[j] = rg._write(v);
      row[k];
   endmethod

   method Action doStatic3(Bit#(w) ridx, Bit#(w) j, Bit#(8) v);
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
      let row = ragged[ridx];
      row[j] = rg._write(v);
      row[3];
   endmethod

   method Bit#(8) rd() = rg;
endmodule

(* synthesize *)
module sysSymVecIndexEdgeBSV(Empty);
   OobActIfc#(4)  oa4 <- mkOobActionFwd;
   VarLenArrIfc#(2) vl2 <- mkVarLenArrUpd;
   VarLenArrIfc#(3) vl3 <- mkVarLenArrUpd;
   VarLenArrIfc#(5) vl5 <- mkVarLenArrUpd;
   VarLenArrIfc#(3) v34 <- mkVarLenArr34;
   Chain12Ifc#(4)   c12 <- mkChain12Upd;
   NegBit1Ifc#(3)   nb3 <- mkNegBit1Idx;
   NegBit1Ifc#(4)   nb4 <- mkNegBit1Idx;
   NegBit1Ifc#(5)   nb5 <- mkNegBit1Idx;
   GuardedSymIdxIfc#(2, 8) gs2 <- mkGuardedSymIdx;
   GuardedSymIdxIfc#(5, 8) gs5 <- mkGuardedSymIdx;
   DynRowUpdIfc#(3) dr3 <- mkDynRowUpd;
   DynRowUpdIfc#(6) dr6 <- mkDynRowUpd;
   TableRowMixedIfc#(4) tr4 <- mkTableRowMixedUpd;
   RaggedActIfc#(4) rag4 <- mkRaggedAct;
   RaggedActIfc#(8) rag8 <- mkRaggedAct;

   Reg#(Bit#(4)) step <- mkReg(0);

   rule s0 (step == 0);
      // OOB concrete-update + symbolic-select must not overwrite r.
      oa4.run(False, 3'd5, 4'd0, 4'd5, 8'hEE);
      Vector#(12, Bit#(4)) idxs = newVector;
      idxs[0]  = 4'd0;
      idxs[1]  = 4'd9;  // OOB
      idxs[2]  = 4'd1;
      idxs[3]  = 4'd2;
      idxs[4]  = 4'd15; // OOB
      idxs[5]  = 4'd3;
      idxs[6]  = 4'd4;
      idxs[7]  = 4'd5;
      idxs[8]  = 4'd6;
      idxs[9]  = 4'd7;
      idxs[10] = 4'd8;  // OOB
      idxs[11] = 4'd2;
      c12.apply12(idxs, 8'h10);
      tr4.put(1'd1, 2'd1, 4'd3, 8'h40);
      // Ragged short row (len 2), j = k = 3 (OOB): must not write.
      rag4.doDyn(0, 3, 3, 8'hAA);
      rag8.doDyn(0, 3, 3, 8'hAA);
      step <= 1;
   endrule

   rule s1 (step == 1);
      $display("oa_oob_conc=%02h rag1=%0h/%0h", oa4.peek, rag4.rd(), rag8.rd());
      // Symbolic-symbolic OOB must not overwrite r.
      oa4.run(True, 3'd0, 4'd5, 4'd6, 8'hDD);
      // Ragged short row, j = k = 1 (in bounds): writes 0x11.
      rag4.doDyn(0, 1, 1, 8'h11);
      rag8.doDyn(0, 1, 1, 8'h11);
      step <= 2;
   endrule

   rule s2 (step == 2);
      $display("oa_oob_sym=%02h rag2=%0h/%0h", oa4.peek, rag4.rd(), rag8.rd());
      // In-range u = 2, s = 2 writes 0x77.
      oa4.run(False, 3'd2, 4'd0, 4'd2, 8'h77);
      // Ragged long row (len 4), j = k = 3 (in bounds): writes 0x22.
      rag4.doDyn(1, 3, 3, 8'h22);
      rag8.doDyn(1, 3, 3, 8'h22);
      $display("vl_a=%02h,%02h,%02h,%02h",
               vl2.get(False, 3'd0, 2'd2, 3'd2),
               vl3.get(False, 3'd0, 3'd2, 3'd2),
               vl5.get(False, 3'd0, 5'd2, 3'd2),
               v34.get(False, 3'd0, 3'd3, 3'd3));
      $display("dr_a=%02h,%02h tr_a=%02h",
               dr3.row(3'd5, 3'd0, 8'hC0), dr6.row(6'd40, 6'd2, 8'hD2),
               tr4.get(1'd1, 2'd1));
      step <= 3;
   endrule

   rule s3 (step == 3);
      $display("oa_in=%02h rag3=%0h/%0h", oa4.peek, rag4.rd(), rag8.rd());
      // OOB outer row (ridx = 2), j = k = 0: must not write.
      rag4.doDyn(2, 0, 0, 8'hBB);
      rag8.doDyn(2, 0, 0, 8'hBB);
      $display("vl_b=%02h dr_b=%02h,%02h tr_b=%02h",
               vl3.get(True, 3'd0, 3'd1, 3'd1),
               dr3.row(3'd6, 3'd2, 8'hC2), dr6.row(6'd0, 6'd3, 8'hD3),
               tr4.get(1'd1, 2'd3));
      let cv = c12.rdAll;
      $display("c12=%02h,%02h,%02h,%02h,%02h,%02h,%02h,%02h",
               cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7]);
      $display("nb=%02h,%02h,%02h gs=%02h,%02h",
               nb3.sel, nb4.sel, nb5.sel, gs2.selGuarded, gs5.selGuarded);
      step <= 4;
   endrule

   rule s4 (step == 4);
      $display("rag4=%0h/%0h dr_c=%02h tr_c=%02h",
               rag4.rd(), rag8.rd(),
               dr3.row(3'd7, 3'd3, 8'hC3), tr4.get(1'd0, 2'd1));
      // Static select row[3] on short row with j = 3: must not write.
      rag4.doStatic3(0, 3, 8'hCC);
      rag8.doStatic3(0, 3, 8'hCC);
      step <= 5;
   endrule

   rule s5 (step == 5);
      $display("rag5=%0h/%0h", rag4.rd(), rag8.rd());
      // Static select row[3] on long row with j = 3: writes 0x33.
      rag4.doStatic3(1, 3, 8'h33);
      rag8.doStatic3(1, 3, 8'h33);
      step <= 6;
   endrule

   rule s6 (step == 6);
      $display("rag6=%0h/%0h", rag4.rd(), rag8.rd());
      $finish(0);
   endrule
endmodule
