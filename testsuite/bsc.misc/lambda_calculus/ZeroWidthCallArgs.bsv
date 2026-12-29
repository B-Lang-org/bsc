// Regression test for -ddumpLambdaCalculus and -ddumpSAL: a call of a method
// or of a noinline function passes one actual per port of each argument, as
// the definition expects (none for a void argument, and one for each field
// of a split argument, the zero-width fields included).

import SplitPorts::*;

typedef struct {
   Bit#(0) addr;
   Bit#(8) data;
} AddrData deriving (Bits, Eq);

typedef struct {
   Bit#(0) z1;
   Bit#(0) z2;
} AllZeroStruct deriving (Bits, Eq);

(* noinline *)
function Bit#(8) fnVoidFirst(void u, Bit#(8) x);
   return x ^ 8'h0f;
endfunction

(* noinline *)
function Bit#(8) fnZeroFirst(Bit#(0) z, Bit#(8) x);
   return x + 8'h03;
endfunction

(* noinline *)
function Bit#(8) fnSplitArg(ShallowSplit#(AddrData) req);
   AddrData x = unShallowSplit(req);
   return x.data + 8'h10;
endfunction

(* noinline *)
function Bit#(8) fnAllZeroArg(ShallowSplit#(AllZeroStruct) az, Bit#(8) x);
   return x + 8'h01;
endfunction

interface ZeroWidthCallArgsIfc;
   method Action putZeroFirst(Bit#(0) z, Bit#(8) x);
   method Action putSplit(ShallowSplit#(AddrData) req);
   method Bit#(8) addAllZero(ShallowSplit#(AllZeroStruct) az, Bit#(8) x);
endinterface

(* synthesize *)
module mkZeroWidthCallArgsLeaf(ZeroWidthCallArgsIfc);
   Reg#(Bit#(8)) a <- mkReg(0);
   Reg#(Bit#(8)) b <- mkReg(0);

   method Action putZeroFirst(Bit#(0) z, Bit#(8) x);
      a <= x;
   endmethod

   method Action putSplit(ShallowSplit#(AddrData) req);
      b <= unShallowSplit(req).data;
   endmethod

   method Bit#(8) addAllZero(ShallowSplit#(AllZeroStruct) az, Bit#(8) x) = a + b + x;
endmodule

(* synthesize *)
module sysZeroWidthCallArgs();
   ZeroWidthCallArgsIfc leaf <- mkZeroWidthCallArgsLeaf;
   Reg#(Bit#(8)) r <- mkReg(8'h23);
   Reg#(Bit#(8)) s <- mkReg(0);
   Reg#(Bit#(8)) t <- mkReg(0);

   rule go;
      s <= fnVoidFirst(?, r) + fnZeroFirst(0, r)
           + fnSplitArg(tagged ShallowSplit (AddrData { addr: 0, data: r }))
           + fnAllZeroArg(tagged ShallowSplit (AllZeroStruct { z1: 0, z2: 0 }), r);
   endrule

   rule put;
      leaf.putZeroFirst(0, r);
      leaf.putSplit(tagged ShallowSplit (AddrData { addr: 0, data: s }));
      t <= leaf.addAllZero(tagged ShallowSplit (AllZeroStruct { z1: 0, z2: 0 }), s);
   endrule
endmodule
