// Co-simulation and SAT tests for dynamic Vector select and update with
// symbolic-width indices (Bit#(w), UInt#(w), Bit#(TLog#(n))) on fixed-length
// vectors:
//   - Vector#(4, Reg#(Bit#(8))) read/write at w = 1, 2, 4, 70 (>64-bit) with
//     out-of-bounds write safety and SAT-disjoint rules (0 G0010 in Yices & STP)
//   - Vector#(5, Bit#(m)) non-power-of-2 value vector with chained symbolic
//     updates, read-after-write, mixed concrete/symbolic accesses, and wide
//     (w = 70, m = 70) specialization
//   - Vector#(1, Reg#(Bit#(m))) single-element edge case (log2(1) == 0)
//   - Vector#(4, FIFO#(Bit#(m))) + FIFO#(Bit#(w)) implicit-predicate preservation
//   - Fixed-length Vector#(4, Bit#(8)) indexed by Bit#(TLog#(n))
//   - Disjoint simultaneous writes under i != j and swap rule (0 G0004/G0010)
//   - Out-of-range read returns unspecified value (0xAA), not a live element

import Vector::*;
import FIFO::*;

interface SymRegVecIfc#(numeric type w);
   method Bit#(8) rd(Bit#(w) idx);
   method Bit#(8) rdUInt(UInt#(w) idx);
   method Action  wr(Bit#(w) idx, Bit#(8) val);
   method Bit#(32) dumpAll;
   method Action  triggerSat(Bit#(w) idx);
   method Bit#(8) satRes;
endinterface

(* synthesize *)
module mkSymRegVec(SymRegVecIfc#(w))
   provisos (Add#(1, _w, w));
   Vector#(4, Reg#(Bit#(8))) regs <- replicateM(mkReg(8'h10));
   Reg#(Bool)    satGo  <- mkReg(False);
   Reg#(Bit#(w)) satIdx <- mkReg(0);
   Reg#(Bit#(8)) satOut <- mkReg(0);

   // Disjoint rules exclusive through a symbolic-index select
   // (regs[satIdx] == 8'h10 vs regs[satIdx] == 8'hC2): both Yices and STP
   // must prove disjointness with 0 G0010 warnings.
   rule rSat0 (satGo && regs[satIdx] == 8'h10);
      satOut <= regs[satIdx] + 1;
      satGo  <= False;
   endrule
   rule rSat1 (satGo && regs[satIdx] == 8'hC2);
      satOut <= regs[satIdx] + 2;
      satGo  <= False;
   endrule

   method Bit#(8) rd(Bit#(w) idx) = regs[idx];
   method Bit#(8) rdUInt(UInt#(w) idx) = regs[idx];
   method Action wr(Bit#(w) idx, Bit#(8) val);
      regs[idx] <= val;
   endmethod
   method Bit#(32) dumpAll = { regs[3], regs[2], regs[1], regs[0] };
   method Action triggerSat(Bit#(w) idx) if (!satGo);
      satIdx <= idx;
      satGo  <= True;
   endmethod
   method Bit#(8) satRes = satOut;
endmodule

interface SymValVecIfc#(numeric type w, numeric type m);
   method Action  upd1(Bit#(w) idx, Bit#(m) val);
   method Action  upd2(Bit#(w) idx1, Bit#(m) val1, Bit#(w) idx2, Bit#(m) val2);
   method Bit#(m) updAndRead(Bit#(w) updIdx, Bit#(m) updVal, Bit#(w) rdIdx);
   method Bit#(m) rdSym(Bit#(w) idx);
   method Bit#(m) rdConc(Bit#(3) idx);
   method Vector#(5, Bit#(m)) rdAll;
endinterface

(* synthesize *)
module mkSymValVec(SymValVecIfc#(w, m))
   provisos (Add#(1, _w, w), Add#(4, _m, m));
   Reg#(Vector#(5, Bit#(m))) rv <- mkReg(genWith(fromInteger));

   method Action upd1(Bit#(w) idx, Bit#(m) val);
      Vector#(5, Bit#(m)) v = rv;
      v[idx] = val;
      rv <= v;
   endmethod

   method Action upd2(Bit#(w) idx1, Bit#(m) val1, Bit#(w) idx2, Bit#(m) val2);
      Vector#(5, Bit#(m)) v = rv;
      v[idx1] = val1;
      v[idx2] = val2;
      rv <= v;
   endmethod

   method Bit#(m) updAndRead(Bit#(w) updIdx, Bit#(m) updVal, Bit#(w) rdIdx);
      Vector#(5, Bit#(m)) v = rv;
      v[updIdx] = updVal;
      return v[rdIdx];
   endmethod

   method Bit#(m) rdSym(Bit#(w) idx)  = rv[idx];
   method Bit#(m) rdConc(Bit#(3) idx) = rv[idx];
   method Vector#(5, Bit#(m)) rdAll   = rv;
endmodule

interface SymOneVecIfc#(numeric type w, numeric type m);
   method Action  wr(Bit#(w) idx, Bit#(m) val);
   method Bit#(m) rd(Bit#(w) idx);
   method Bit#(m) peek0;
endinterface

(* synthesize *)
module mkSymOneVec(SymOneVecIfc#(w, m))
   provisos (Add#(1, _w, w), Add#(1, _m, m));
   Vector#(1, Reg#(Bit#(m))) r <- replicateM(mkReg(5));
   method Action  wr(Bit#(w) idx, Bit#(m) val);
      r[idx] <= val;
   endmethod
   method Bit#(m) rd(Bit#(w) idx) = r[idx];
   method Bit#(m) peek0 = r[0];
endmodule

interface SymFifoVecIfc#(numeric type w, numeric type m);
   method Action  enqAt(Bit#(w) idx, Bit#(m) val);
   method ActionValue#(Bit#(m)) deqAt(Bit#(w) idx);
   method Action  pushIdx(Bit#(w) idx);
   method Bit#(m) lastPopped;
endinterface

(* synthesize *)
module mkSymFifoVec(SymFifoVecIfc#(w, m))
   provisos (Add#(1, _w, w), Add#(4, _m, m));
   Vector#(4, FIFO#(Bit#(m))) fs <- replicateM(mkFIFO);
   FIFO#(Bit#(w)) idxQ <- mkFIFO;
   Reg#(Bit#(m))  outR <- mkReg(0);

   // Exercises implicit predicates on both the index (idxQ.first) and the
   // selected interface element (fs[idx].first / deq).
   (* descending_urgency = "deqAt, popViaIdxQ" *)
   rule popViaIdxQ;
      Bit#(w) ix = idxQ.first;
      idxQ.deq;
      outR <= fs[ix].first;
      fs[ix].deq;
   endrule

   method Action enqAt(Bit#(w) idx, Bit#(m) val);
      fs[idx].enq(val);
   endmethod

   method ActionValue#(Bit#(m)) deqAt(Bit#(w) idx);
      Bit#(m) v = fs[idx].first;
      fs[idx].deq;
      return v;
   endmethod

   method Action pushIdx(Bit#(w) idx);
      idxQ.enq(idx);
   endmethod

   method Bit#(m) lastPopped = outR;
endmodule

interface SymTLogIdxIfc#(numeric type n);
   method Bit#(8) sel(Bit#(TLog#(n)) idx);
endinterface

(* synthesize *)
module mkSymTLogIdx(SymTLogIdxIfc#(n))
   provisos (Add#(2, _n, n));
   Vector#(4, Bit#(8)) tbl = newVector;
   tbl[0] = 8'hA0;
   tbl[1] = 8'hB1;
   tbl[2] = 8'hC2;
   tbl[3] = 8'hD3;
   method Bit#(8) sel(Bit#(TLog#(n)) idx) = tbl[idx];
endmodule

interface WrNeRegsIfc#(numeric type w);
   method Action wrNe(Bit#(w) i, Bit#(w) j, Bit#(8) a, Bit#(8) b);
   method Action triggerSwap(Bit#(w) a, Bit#(w) b);
   method Bit#(32) dumpAll;
endinterface

(* synthesize *)
module mkWrNeRegs(WrNeRegsIfc#(w))
   provisos (Add#(2, _w, w));
   Vector#(4, Reg#(Bit#(8))) regs <- replicateM(mkReg(8'h10));
   Reg#(Bool)    doSwap <- mkReg(False);
   Reg#(Bit#(w)) swapA  <- mkReg(0);
   Reg#(Bit#(w)) swapB  <- mkReg(0);

   rule rSwap (doSwap && swapA != swapB);
      regs[swapA] <= regs[swapB];
      regs[swapB] <= regs[swapA];
      doSwap <= False;
   endrule

   method Action wrNe(Bit#(w) i, Bit#(w) j, Bit#(8) a, Bit#(8) b) if (!doSwap);
      if (i != j) begin
         regs[i] <= a;
         regs[j] <= b;
      end
   endmethod

   method Action triggerSwap(Bit#(w) a, Bit#(w) b) if (!doSwap);
      swapA  <= a;
      swapB  <= b;
      doSwap <= True;
   endmethod

   method Bit#(32) dumpAll = { regs[3], regs[2], regs[1], regs[0] };
endmodule

interface OobReadIfc#(numeric type w);
   method Bit#(8) sel(Bit#(w) i);
endinterface

(* synthesize *)
module mkOobReadUndet(OobReadIfc#(w));
   Reg#(Vector#(4, Bit#(8))) rv <- mkReg(unpack(32'hD3C2B1A0));
   method Bit#(8) sel(Bit#(w) i) = rv[i];
endmodule

(* synthesize *)
module sysSymVecIndexBSV(Empty);
   SymRegVecIfc#(1)  rv1  <- mkSymRegVec;
   SymRegVecIfc#(2)  rv2  <- mkSymRegVec;
   SymRegVecIfc#(4)  rv4  <- mkSymRegVec;
   SymRegVecIfc#(70) rv70 <- mkSymRegVec;

   SymValVecIfc#(1, 8)   vv1  <- mkSymValVec;
   SymValVecIfc#(3, 12)  vv3  <- mkSymValVec;
   SymValVecIfc#(6, 8)   vv6  <- mkSymValVec;
   SymValVecIfc#(70, 70) vv70 <- mkSymValVec;

   SymOneVecIfc#(1, 8)  ov1 <- mkSymOneVec;
   SymOneVecIfc#(4, 10) ov4 <- mkSymOneVec;

   SymFifoVecIfc#(3, 8)  fv3 <- mkSymFifoVec;
   SymFifoVecIfc#(4, 12) fv4 <- mkSymFifoVec;

   SymTLogIdxIfc#(2)  tl2  <- mkSymTLogIdx;
   SymTLogIdxIfc#(4)  tl4  <- mkSymTLogIdx;
   SymTLogIdxIfc#(16) tl16 <- mkSymTLogIdx;

   WrNeRegsIfc#(5)  wn5  <- mkWrNeRegs;
   OobReadIfc#(4)   or4  <- mkOobReadUndet;
   OobReadIfc#(70)  or70 <- mkOobReadUndet;

   Reg#(Bit#(4)) step <- mkReg(0);

   rule s0 (step == 0);
      rv1.wr(1'd1, 8'hA1);
      rv2.wr(2'd3, 8'hB3);
      rv4.wr(4'd2, 8'hC2);
      rv70.wr(70'd2, 8'hD2);
      vv1.upd1(1'd1, 8'h55);
      vv3.upd2(3'd0, 12'h111, 3'd4, 12'h444);
      vv6.upd1(6'd3, 8'h77);
      vv70.upd1(70'd4, (70'h1 << 66) | 70'h5A);
      ov1.wr(1'd0, 8'h99);
      ov4.wr(4'd0, 10'h2AA);
      fv3.enqAt(3'd0, 8'hE0);
      fv4.enqAt(4'd1, 12'h3F1);
      wn5.wrNe(5'd1, 5'd3, 8'hA1, 8'hB3);
      step <= 1;
   endrule

   rule s1 (step == 1);
      fv3.enqAt(3'd1, 8'hE1);
      wn5.triggerSwap(5'd1, 5'd3);
      step <= 2;
   endrule

   rule s2 (step == 2);
      fv3.enqAt(3'd2, 8'hE2);
      step <= 3;
   endrule

   rule s3 (step == 3);
      fv3.enqAt(3'd3, 8'hE3);
      // Out-of-bounds writes must be no-ops.
      rv4.wr(4'd5, 8'hFF);
      rv70.wr((70'h1 << 66) | 70'd2, 8'hEE);
      vv3.upd1(3'd6, 12'hFFF);
      vv6.upd2(6'd5, 8'hFF, 6'd40, 8'hEE);
      vv70.upd1((70'h1 << 65) | 70'd4, 70'hBAD);
      ov1.wr(1'd1, 8'hFF);
      ov4.wr(4'd5, 10'h3FF);
      rv4.triggerSat(4'd2);
      fv4.pushIdx(4'd1);
      step <= 4;
   endrule

   rule s4 (step == 4);
      let d0 <- fv3.deqAt(3'd0);
      fv3.enqAt(3'd6, 8'hFF);
      fv3.pushIdx(3'd2);
      $display("vv3_0=%03h vv3_raw_hit=%03h fv3_deq0=%02h rdu_oob=%02h tl_oob=%02h",
               vv3.rdSym(3'd0), vv3.updAndRead(3'd2, 12'h222, 3'd2), d0,
               rv4.rdUInt(5), tl16.sel(4'd5));
      $display("or_in=%02h,%02h", or4.sel(4'd1), or70.sel(70'd2));
      step <= 5;
   endrule

   rule s5 (step == 5);
      fv3.enqAt(3'd2, 8'hE4);
      $display("or_oob=%02h,%02h", or4.sel(4'd5), or70.sel((70'h1 << 64) | 70'd1));
      step <= 6;
   endrule

   rule s6 (step == 6);
      $display("fv3_pop1=%02h", fv3.lastPopped);
      fv3.pushIdx(3'd2);
      step <= 7;
   endrule

   rule s7 (step == 7);
      step <= 8;
   endrule

   rule s8 (step == 8);
      let a3 = vv3.rdAll;
      let a6 = vv6.rdAll;
      $display("rv1=%08h rd1=%02h", rv1.dumpAll, rv1.rd(1'd1));
      $display("rv2=%08h rd3=%02h", rv2.dumpAll, rv2.rd(2'd3));
      $display("rv4=%08h rd2=%02h rdu2=%02h sat=%02h",
               rv4.dumpAll, rv4.rd(4'd2), rv4.rdUInt(2), rv4.satRes);
      $display("rv70=%08h rd2=%02h", rv70.dumpAll, rv70.rd(70'd2));
      $display("vv1=%02h,%02h raw=%02h", vv1.rdConc(0), vv1.rdSym(1'd1), vv1.updAndRead(1'd0, 8'hAB, 1'd0));
      $display("vv3=%03h,%03h,%03h,%03h,%03h raw_oob=%03h",
               a3[0], a3[1], a3[2], a3[3], vv3.rdSym(3'd4),
               vv3.updAndRead(3'd6, 12'h999, 3'd4));
      $display("vv6=%02h,%02h,%02h,%02h,%02h raw=%02h",
               a6[0], a6[1], a6[2], vv6.rdSym(6'd3), a6[4],
               vv6.updAndRead(6'd1, 8'h88, 6'd1));
      $display("vv70=%018h,%018h", vv70.rdSym(70'd4), vv70.rdConc(1));
      $display("ov1=%02h,%02h ov4=%03h,%03h", ov1.peek0, ov1.rd(1'd0), ov4.peek0, ov4.rd(4'd0));
      $display("fv3_pop2=%02h fv4_pop=%03h", fv3.lastPopped, fv4.lastPopped);
      $display("tl=%02h,%02h,%02h wn5=%08h", tl2.sel(1'd1), tl4.sel(2'd3), tl16.sel(4'd2), wn5.dumpAll);
      $finish(0);
   endrule
endmodule
