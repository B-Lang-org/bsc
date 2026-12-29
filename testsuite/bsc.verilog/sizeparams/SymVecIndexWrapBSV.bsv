// Dynamic select and update with an index of symbolic width:
//   - a literal index wraps at the width of each instance: -1 is the last
//     value of the index type
//   - an update of one element of a matrix whose row index has symbolic
//     width, followed by a write of the whole matrix or by a select with a
//     constant column

import Vector::*;

interface LitWrapIfc#(numeric type w);
   method Bit#(w)  idx;
   method Bit#(8)  sel;
   method Bit#(64) upd(Bit#(8) x);
endinterface

(* synthesize *)
module mkLitWrap(LitWrapIfc#(w));
   Vector#(8, Bit#(8)) v = unpack(64'h1706F5E4D3C2B1A0);
   Bit#(w) k = -1;

   method idx = k;
   method sel = v[k];
   method Bit#(64) upd(Bit#(8) x);
      Vector#(8, Bit#(8)) t = v;
      t[k] = x;
      return pack(t);
   endmethod
endmodule

interface NestedUpdIfc#(numeric type wr, numeric type wc);
   method Action    put(Bit#(wr) r, Bit#(wc) c, Bit#(8) x);
   method Bit#(8)   updSel3(Bit#(wr) ur, Bit#(wc) uc, Bit#(8) x, Bit#(wr) sr);
   method Bit#(120) all;
endinterface

(* synthesize *)
module mkNestedUpd(NestedUpdIfc#(wr, wc));
   Reg#(Vector#(3, Vector#(5, Bit#(8)))) m <-
      mkReg(unpack(120'h4E4D4C4B4A_2928272625_0403020100));

   // a write of the whole matrix after an update of one element
   method Action put(Bit#(wr) r, Bit#(wc) c, Bit#(8) x);
      Vector#(3, Vector#(5, Bit#(8))) t = m;
      t[r][c] = x;
      m <= t;
   endmethod

   // a select with a constant column after an update of one element
   method Bit#(8) updSel3(Bit#(wr) ur, Bit#(wc) uc, Bit#(8) x, Bit#(wr) sr);
      Vector#(3, Vector#(5, Bit#(8))) t = m;
      t[ur][uc] = x;
      return t[sr][3];
   endmethod

   method all = pack(m);
endmodule

(* synthesize *)
module sysSymVecIndexWrapBSV(Empty);
   LitWrapIfc#(1) l1 <- mkLitWrap;
   LitWrapIfc#(2) l2 <- mkLitWrap;
   LitWrapIfc#(3) l3 <- mkLitWrap;
   NestedUpdIfc#(2, 3) n23 <- mkNestedUpd;
   NestedUpdIfc#(3, 4) n34 <- mkNestedUpd;

   Reg#(Bit#(5)) step <- mkReg(0);

   rule count;
      step <= step + 1;
      if (step == 16) $finish(0);
   endrule

   // -1 is index 1, 3 and 7.
   rule literal (step == 0);
      $display("lit idx=%h,%h,%h sel=%h,%h,%h", l1.idx, l2.idx, l3.idx,
               l1.sel, l2.sel, l3.sel);
      $display("lit upd=%h,%h,%h", l1.upd(8'h77), l2.upd(8'h77), l3.upd(8'h77));
   endrule

   // The row of the select is in range.  The row of the update is 0 to 3
   // (row 3 is out of range) and its column is 3 or 4.
   rule select (step < 12);
      Bit#(2) ur = step[1:0];
      Bit#(3) uc = (step[2] == 1) ? 3 : 4;
      Bit#(2) sr = (step < 4) ? 0 : ((step < 8) ? 1 : 2);
      $display("%d updSel3=%h,%h", step,
               n23.updSel3(ur, uc, 8'h77, sr),
               n34.updSel3(zeroExtend(ur), zeroExtend(uc), 8'h77, zeroExtend(sr)));
   endrule

   // Two updates in range, one with its row and one with its column out of
   // range.
   rule write (step >= 12 && step < 16);
      Bit#(2) r = case (step) 12: 0; 13: 2; 14: 3; default: 1; endcase;
      Bit#(3) c = case (step) 12: 0; 13: 4; 14: 1; default: 7; endcase;
      n23.put(r, c, { 4'hE, step[3:0] });
      n34.put(zeroExtend(r), zeroExtend(c), { 4'hE, step[3:0] });
   endrule

   rule dump (step == 16);
      $display("all %h", n23.all);
      $display("all %h", n34.all);
   endrule
endmodule
