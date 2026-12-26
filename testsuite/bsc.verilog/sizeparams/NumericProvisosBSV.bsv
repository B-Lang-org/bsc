package NumericProvisosBSV;

typedef struct {
   Bit#(hi_w) hi;
   Bit#(lo_w) lo;
} SplitPkt#(numeric type hi_w, numeric type lo_w) deriving (Bits, Eq);

typedef struct {
   Bit#(w) data;
   Bit#(8) tag;
} TaggedPkt#(numeric type w) deriving (Bits, Eq);

// 1. Add# with auxiliary k (Bit#(k) requires default lo_w = 2)
interface AddSplitIfc#(numeric type hi_w, numeric type lo_w);
   method SplitPkt#(hi_w, lo_w) splitFlip(Bit#(TAdd#(hi_w, lo_w)) word);
endinterface

(* synthesize *)
module mkAddSplit (AddSplitIfc#(hi_w, lo_w))
   provisos (Add#(1, k, lo_w));
   method SplitPkt#(hi_w, lo_w) splitFlip(Bit#(TAdd#(hi_w, lo_w)) word);
      Bit#(hi_w) h = truncateLSB(word);
      Bit#(lo_w) l = truncate(word);
      Bit#(k) upper = truncateLSB(l);
      return SplitPkt { hi: h, lo: { upper, ~l[0] } };
   endmethod
endmodule

// 2. Add# + stateful Reg#(Bit#(k)) where solver proves k >= 1 (default w = 5)
interface AddRegIfc#(numeric type w);
   method Action setHi(Bit#(w) x);
   method Bit#(TSub#(w, 4)) getHi();
endinterface

(* synthesize *)
module mkAddReg (AddRegIfc#(w))
   provisos (Add#(4, k, w), Add#(1, a__, k));
   Reg#(Bit#(k)) hiReg <- mkReg(0);
   method Action setHi(Bit#(w) x);
      hiReg <= truncateLSB(x);
   endmethod
   method Bit#(TSub#(w, 4)) getHi() = hiReg;
endmodule

// 3. Log# with fundep-determined interface param lw (only w is a Verilog parameter; default w = 2)
interface LogIfc#(numeric type w, numeric type lw);
   method Bit#(lw) logWidth(Bit#(w) x);
endinterface

(* synthesize *)
module mkLogMod (LogIfc#(w, lw))
   provisos (Log#(w, lw));
   method Bit#(lw) logWidth(Bit#(w) x) = fromInteger(valueOf(lw));
endmodule

// 4. Div# and Mul# with fundep-determined q and d2 (only n, d are Verilog parameters)
interface DivMulIfc#(numeric type n, numeric type d, numeric type q, numeric type d2);
   method Bit#(q)  quotWidth(Bit#(n) x);
   method Bit#(d2) dupD(Bit#(d) y);
endinterface

(* synthesize *)
module mkDivMulMod (DivMulIfc#(n, d, q, d2))
   provisos (Div#(n, d, q), Mul#(2, d, d2));
   method Bit#(q)  quotWidth(Bit#(n) x) = fromInteger(valueOf(q));
   method Bit#(d2) dupD(Bit#(d) y)      = { y, y };
endmodule

// 5. Max#, Min#, NumEq#, and commutative Add#
interface MaxMinEqIfc#(numeric type a, numeric type b, numeric type hi, numeric type lo, numeric type a2);
   method Bit#(hi) hiVal(Bit#(a) x, Bit#(b) y);
   method Bit#(lo) loVal(Bit#(a2) x, Bit#(b) y);
endinterface

function Bit#(c) addSwap(Bit#(b) y, Bit#(a) x) provisos (Add#(b, a, c));
   return { y, x };
endfunction

(* synthesize *)
module mkMaxMinEqMod (MaxMinEqIfc#(a, b, hi, lo, a2))
   provisos (Max#(a, b, hi), Min#(a, b, lo), NumEq#(a, a2), Add#(a, b, ab),
             Add#(p1__, hi, ab), Add#(p2__, lo, a), Add#(p3__, lo, b));
   method Bit#(hi) hiVal(Bit#(a) x, Bit#(b) y);
      Bit#(ab) both = addSwap(y, x);
      return truncate(both) ^ fromInteger(valueOf(hi));
   endmethod
   method Bit#(lo) loVal(Bit#(a2) x, Bit#(b) y);
      return truncate(x) ^ truncate(y);
   endmethod
endmodule

// 6. Struct module argument whose Bits proviso introduces an Add#(w, 8, _v) aux var
interface PktArgIfc#(numeric type w);
   method Bit#(w) readData();
   method Bit#(8) readTag();
endinterface

(* synthesize *)
module mkPktArg#(TaggedPkt#(w) p) (PktArgIfc#(w));
   method Bit#(w) readData() = p.data;
   method Bit#(8) readTag()  = p.tag;
endmodule

(* synthesize *)
module sysNumericProvisosBSV ();
   AddSplitIfc#(4, 8)     sp1 <- mkAddSplit;
   AddRegIfc#(12)         ar1 <- mkAddReg;
   LogIfc#(8, 3)          lg8 <- mkLogMod;
   LogIfc#(9, 4)          lg9 <- mkLogMod;
   DivMulIfc#(7, 2, 4, 4) dm1 <- mkDivMulMod;
   MaxMinEqIfc#(4, 6, 6, 4, 4) mm1 <- mkMaxMinEqMod;
   PktArgIfc#(12)         pa1 <- mkPktArg(TaggedPkt { data: 12'hABC, tag: 8'h5A });

   Reg#(Bit#(3)) step <- mkReg(0);

   rule r0 (step == 0);
      let s = sp1.splitFlip(12'hA5E);
      ar1.setHi(12'h3C9);
      $display("split=%h,%h log=%0d,%0d div=%0d dup=%h mm=%h,%h pkt=%h,%h",
               s.hi, s.lo,
               lg8.logWidth(0), lg9.logWidth(0),
               dm1.quotWidth(0), dm1.dupD(2'b10),
               mm1.hiVal(4'h5, 6'h12), mm1.loVal(4'h5, 6'h12),
               pa1.readData(), pa1.readTag());
      step <= 1;
   endrule

   rule r1 (step == 1);
      $display("addReg=%h", ar1.getHi());
      $finish(0);
   endrule
endmodule

endpackage
