// Negative tests for out-of-scope symbolic-length Vector operations:
//   - Monadic/stateful Vector generation (replicateM / joinActions) fails cleanly
//   - Folding a symbolic-length Vector with Action accumulator reports G0129
//   - Calling an argument-taking submodule method with a genvar argument reports G0129
//   - Dynamic Bit select on a symbolic-length Vector of non-bit elements reports G0129
//   - Implicit condition depending on a fold accumulator reports G0129

import Vector::*;
import FIFO::*;

interface BadVecRegIfc#(numeric type n);
   method Bit#(8) rd0();
endinterface

module mkBadSymVecReg(BadVecRegIfc#(n))
   provisos (Add#(1, _n, n));
   Vector#(n, Reg#(Bit#(8))) rs <- replicateM(mkReg(0));
   method Bit#(8) rd0() = rs[0];
endmodule

interface BadActIfc#(numeric type n);
   method Action go(Vector#(n, Bit#(8)) v);
endinterface

module mkBadFoldAction(BadActIfc#(n))
   provisos (Add#(1, _n, n));
   Reg#(Bit#(8)) r <- mkReg(0);
   function Action combine(Action a, Action b);
      return action a; b; endaction;
   endfunction
   method Action go(Vector#(n, Bit#(8)) v);
      function Action wr(Bit#(8) x) = action r <= x; endaction;
      foldl(combine, noAction, map(wr, v));
   endmethod
endmodule

interface LutIfc;
   method Bit#(8) lookup(Bit#(8) k);
endinterface

(* synthesize *)
module mkLut(LutIfc);
   method Bit#(8) lookup(Bit#(8) k) = k ^ 8'h5A;
endmodule

interface BadSubCallIfc#(numeric type n);
   method Vector#(n, Bit#(8)) run();
endinterface

module mkBadGenSubCall(BadSubCallIfc#(n))
   provisos (Add#(1, _n, n));
   LutIfc lut <- mkLut;
   method Vector#(n, Bit#(8)) run();
      function Bit#(8) f(Integer i) = lut.lookup(fromInteger(i));
      return genWith(f);
   endmethod
endmodule

interface BadNonBitSelIfc#(numeric type n);
   method Bit#(8) sel(Bit#(4) idx);
endinterface

module mkBadDynSelNonBit(BadNonBitSelIfc#(n))
   provisos (Add#(1, _n, n));
   method Bit#(8) sel(Bit#(4) idx);
      Vector#(n, Integer) v = genVector;
      return fromInteger(select(v, idx));
   endmethod
endmodule

interface BadAccPredIfc#(numeric type n);
   method Bit#(8) run(Vector#(n, Bit#(8)) v);
endinterface

module mkBadAccPred(BadAccPredIfc#(n))
   provisos (Add#(1, _n, n));
   FIFO#(Bit#(8)) f <- mkFIFO;
   method Bit#(8) run(Vector#(n, Bit#(8)) v);
      function Bit#(8) step(Bit#(8) acc, Bit#(8) x) = (acc == 0) ? f.first : (acc + x);
      return foldl(step, 0, v);
   endmethod
endmodule

interface BadNoInlineRegIfc#(numeric type n, numeric type w);
   method Vector#(n, Bit#(w)) rd();
endinterface

module mkBadNoInlineReg(BadNoInlineRegIfc#(n, w))
   provisos (Add#(1, _n, n), Add#(1, _w, w));
   Reg#(Vector#(n, Bit#(w))) rv <- mkReg(genWith(fromInteger));
   method Vector#(n, Bit#(w)) rd() = rv;
endmodule
