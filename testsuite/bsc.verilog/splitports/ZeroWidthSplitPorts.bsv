// Co-simulation regression test for SplitPorts (ShallowSplit, DeepSplit,
// SplitVector) with zero-width fields, including Bit#(TLog#(1)) address
// before data, all-zero structs before other arguments and as ActionValue
// results, 32-bit word boundary with leading Bit#(0), and noinline functions.

import SplitPorts::*;
import SplitVector::*;
import Vector::*;

typedef struct {
   Bit#(TLog#(1)) addr;
   Bit#(8)        data;
} AddrData deriving (Bits, Eq);

typedef struct {
   Bit#(8) hi;
   Bit#(0) mid;
   Bit#(4) lo;
} MidZero deriving (Bits, Eq);

typedef struct {
   Bit#(0) z1;
   Bit#(0) z2;
} AllZeroStruct deriving (Bits, Eq);

typedef struct {
   Bit#(0)  tag;
   AddrData payload;
} DeepAddrData deriving (Bits, Eq);

typedef struct {
   Bit#(0)  z;
   Bit#(32) word;
} ZeroPlus32 deriving (Bits, Eq);

typedef struct {
   Vector#(2, Bit#(0)) z;
   Bit#(8)             x;
} DeepZeroVec deriving (Bits, Eq);

(* noinline *)
function ShallowSplit#(AddrData) fnSplitAddrData(ShallowSplit#(AddrData) req);
   AddrData x = unShallowSplit(req);
   return tagged ShallowSplit (AddrData { addr: 0, data: x.data + 8'h10 });
endfunction

(* noinline *)
function ShallowSplit#(ZeroPlus32) fnSplitAllZeroArg(ShallowSplit#(AllZeroStruct) az, Bit#(8) x);
   return tagged ShallowSplit (ZeroPlus32 { z: 0, word: 32'h12345600 | zeroExtend(x) });
endfunction

(* noinline *)
function ShallowSplit#(AllZeroStruct) fnSplitAllZeroRes(Bit#(8) x);
   return tagged ShallowSplit (AllZeroStruct { z1: 0, z2: 0 });
endfunction

interface ZeroWidthSplitIfc;
   method Action putAddrData(ShallowSplit#(AddrData) req);
   method ShallowSplit#(AddrData) getAddrData;
   method ActionValue#(ShallowSplit#(AddrData)) avAddrData(ShallowSplit#(AddrData) req);
   method Action putMidZero(ShallowSplit#(MidZero) req);
   method ShallowSplit#(MidZero) getMidZero;
   method Action putAllZeroBefore(ShallowSplit#(AllZeroStruct) az, Bit#(8) x);
   method ShallowSplit#(AllZeroStruct) getAllZero;
   method ActionValue#(ShallowSplit#(AllZeroStruct)) avAllZero(Bit#(8) x);
   method Action putDeep(DeepSplit#(DeepAddrData) req);
   method DeepSplit#(DeepAddrData) getDeep;
   method Action putZero32(ShallowSplit#(ZeroPlus32) req);
   method ShallowSplit#(ZeroPlus32) getZero32;
   method Action putSplitVecs(SplitVector#(0, Bit#(8)) emptyV,
                              SplitVector#(3, Bit#(0)) zeroV,
                              Bit#(8) tail);
   method Action putZeroVecOnly(SplitVector#(3, Bit#(0)) zeroV);
   method SplitVector#(3, Bit#(0)) getZeroVec;
   method Action putDeepZeroVec(DeepSplit#(DeepZeroVec) d);
   method ActionValue#(ShallowSplit#(MidZero)) avMidZero(ShallowSplit#(MidZero) req);
   method Bit#(8) getAfterAllZero;
   method Bit#(8) getAvAllZeroState;
   method Bit#(8) getVecTail;
   method Bit#(8) getDeepVecX;
endinterface

(* synthesize *)
module mkZeroWidthSplitSub(ZeroWidthSplitIfc);
   Reg#(AddrData)     rAD     <- mkReg(AddrData { addr: 0, data: 0 });
   Reg#(MidZero)      rMZ     <- mkReg(MidZero { hi: 0, mid: 0, lo: 0 });
   Reg#(Bit#(8))      rAfter  <- mkReg(0);
   Reg#(Bit#(8))      rAvAZ   <- mkReg(0);
   Reg#(DeepAddrData) rDeep   <- mkReg(DeepAddrData { tag: 0, payload: AddrData { addr: 0, data: 0 } });
   Reg#(ZeroPlus32)   rZ32    <- mkReg(ZeroPlus32 { z: 0, word: 0 });
   Reg#(Bit#(8))      rTail   <- mkReg(0);
   Reg#(Vector#(3, Bit#(0))) rZVec <- mkRegU;
   Reg#(Bit#(8))      rDeepVX <- mkReg(0);

   method Action putAddrData(ShallowSplit#(AddrData) req);
      rAD <= unShallowSplit(req);
   endmethod

   method ShallowSplit#(AddrData) getAddrData;
      return tagged ShallowSplit rAD;
   endmethod

   method ActionValue#(ShallowSplit#(AddrData)) avAddrData(ShallowSplit#(AddrData) req);
      AddrData x = unShallowSplit(req);
      rAD <= AddrData { addr: 0, data: x.data + 8'h01 };
      return tagged ShallowSplit (AddrData { addr: 0, data: x.data + 8'h02 });
   endmethod

   method Action putMidZero(ShallowSplit#(MidZero) req);
      rMZ <= unShallowSplit(req);
   endmethod

   method ShallowSplit#(MidZero) getMidZero;
      return tagged ShallowSplit rMZ;
   endmethod

   method Action putAllZeroBefore(ShallowSplit#(AllZeroStruct) az, Bit#(8) x);
      rAfter <= x;
   endmethod

   method ShallowSplit#(AllZeroStruct) getAllZero;
      return tagged ShallowSplit (AllZeroStruct { z1: 0, z2: 0 });
   endmethod

   method ActionValue#(ShallowSplit#(AllZeroStruct)) avAllZero(Bit#(8) x);
      rAvAZ <= x;
      return tagged ShallowSplit (AllZeroStruct { z1: 0, z2: 0 });
   endmethod

   method Action putDeep(DeepSplit#(DeepAddrData) req);
      rDeep <= unDeepSplit(req);
   endmethod

   method DeepSplit#(DeepAddrData) getDeep;
      return tagged DeepSplit rDeep;
   endmethod

   method Action putZero32(ShallowSplit#(ZeroPlus32) req);
      rZ32 <= unShallowSplit(req);
   endmethod

   method ShallowSplit#(ZeroPlus32) getZero32;
      return tagged ShallowSplit rZ32;
   endmethod

   method Action putSplitVecs(SplitVector#(0, Bit#(8)) emptyV,
                              SplitVector#(3, Bit#(0)) zeroV,
                              Bit#(8) tail);
      rTail <= tail;
   endmethod

   method Action putZeroVecOnly(SplitVector#(3, Bit#(0)) zeroV) = noAction;

   method SplitVector#(3, Bit#(0)) getZeroVec = tagged SplitVector rZVec;

   method Action putDeepZeroVec(DeepSplit#(DeepZeroVec) d);
      rDeepVX <= unDeepSplit(d).x;
   endmethod

   method ActionValue#(ShallowSplit#(MidZero)) avMidZero(ShallowSplit#(MidZero) req);
      MidZero m = unShallowSplit(req);
      return tagged ShallowSplit (MidZero { hi: m.hi + 8'h01, mid: 0, lo: m.lo + 4'h1 });
   endmethod

   method getAfterAllZero   = rAfter;
   method getAvAllZeroState = rAvAZ;
   method getVecTail        = rTail;
   method getDeepVecX       = rDeepVX;
endmodule

(* synthesize *)
module sysZeroWidthSplitPorts();
   ZeroWidthSplitIfc sub <- mkZeroWidthSplitSub;
   Reg#(Bit#(3)) step <- mkReg(0);
   Reg#(Bool) flag    <- mkReg(False);
   Reg#(Vector#(3, Bit#(0))) regZVec <- mkRegU;
   Reg#(DeepZeroVec) regDeepZV <- mkReg(DeepZeroVec { z: replicate(0), x: 8'h6d });

   rule r0 (step == 0);
      sub.putAddrData(tagged ShallowSplit (AddrData { addr: 0, data: 8'ha5 }));
      sub.putMidZero(tagged ShallowSplit (MidZero { hi: 8'h3c, mid: 0, lo: 4'hd }));
      sub.putAllZeroBefore(tagged ShallowSplit (AllZeroStruct { z1: 0, z2: 0 }), 8'h7e);
      let _az <- sub.avAllZero(8'h42);
      sub.putDeep(tagged DeepSplit (DeepAddrData { tag: 0, payload: AddrData { addr: 0, data: 8'h91 } }));
      sub.putZero32(tagged ShallowSplit (ZeroPlus32 { z: 0, word: 32'hdeadbeef }));
      sub.putSplitVecs(tagged SplitVector nil, tagged SplitVector regZVec, 8'h5b);
      sub.putZeroVecOnly(tagged SplitVector regZVec);
      sub.putDeepZeroVec(tagged DeepSplit regDeepZV);
      step <= 1;
   endrule

   rule r1 (step == 1);
      AddrData ad     = unShallowSplit(sub.getAddrData);
      MidZero mz      = unShallowSplit(sub.getMidZero);
      AllZeroStruct _ = unShallowSplit(sub.getAllZero);
      DeepAddrData dp = unDeepSplit(sub.getDeep);
      ZeroPlus32 z32  = unShallowSplit(sub.getZero32);
      Vector#(3, Bit#(0)) zv = unSplitVector(sub.getZeroVec);

      AddrData fnAd    = unShallowSplit(fnSplitAddrData(tagged ShallowSplit (AddrData { addr: 0, data: 8'h23 })));
      ZeroPlus32 fnZ32 = unShallowSplit(fnSplitAllZeroArg(tagged ShallowSplit (AllZeroStruct { z1: 0, z2: 0 }), 8'h78));
      AllZeroStruct _2 = unShallowSplit(fnSplitAllZeroRes(8'h11));

      let avResS <- sub.avAddrData(tagged ShallowSplit (AddrData { addr: 0, data: 8'h60 }));
      AddrData avRes = unShallowSplit(avResS);

      $display("step1: ad=%02h mz=%02h_%01h after=%02h avAZ=%02h deep=%02h z32=%08h tail=%02h dvx=%02h zv0=%0d",
               ad.data, mz.hi, mz.lo, sub.getAfterAllZero, sub.getAvAllZeroState,
               dp.payload.data, z32.word, sub.getVecTail, sub.getDeepVecX, zv[0]);
      $display("step1: avAd=%02h fnAd=%02h fnZ32=%08h", avRes.data, fnAd.data, fnZ32.word);
      step <= 2;
   endrule

   // Cross-rule muxing + conditional same-rule merging with zero-width SplitPorts
   rule r2 (step == 2);
      if (flag)
         sub.putAddrData(tagged ShallowSplit (AddrData { addr: 0, data: 8'h10 }));
      else
         sub.putAddrData(tagged ShallowSplit (AddrData { addr: 0, data: 8'h29 }));
      sub.putAllZeroBefore(tagged ShallowSplit (AllZeroStruct { z1: 0, z2: 0 }), 8'h88);
      step <= 3;
   endrule

   // Conditional ActionValue returning <= 64-bit ATTuple results (both
   // 1 real field + Bit#(0) and 2 real fields + Bit#(0))
   rule r2b (step == 3 || step == 4);
      if (flag) begin
         let av1 <- sub.avAddrData(tagged ShallowSplit (AddrData { addr: 0, data: 8'h30 }));
         let av2 <- sub.avMidZero(tagged ShallowSplit (MidZero { hi: 8'h40, mid: 0, lo: 4'h5 }));
         AddrData a1 = unShallowSplit(av1);
         MidZero  m2 = unShallowSplit(av2);
         $display("condAV: av1=%02h av2=%02h_%01h", a1.data, m2.hi, m2.lo);
      end
      flag <= !flag;
      step <= step + 1;
   endrule

   rule r3 (step == 5);
      AddrData ad = unShallowSplit(sub.getAddrData);
      $display("step5: ad=%02h after=%02h", ad.data, sub.getAfterAllZero);
      $finish(0);
   endrule
endmodule
