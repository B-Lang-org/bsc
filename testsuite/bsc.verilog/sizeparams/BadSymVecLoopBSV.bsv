// Negative tests for operations on symbolic-length Vectors that have no
// loop form, or whose range cannot be checked for every instance.  Each
// module must stop with a clean error; none may reach an internal error or
// give a value that differs from the fixed-size elaboration.

import Vector::*;
import Array::*;

function Bit#(8) add8(Bit#(8) a, Bit#(8) b) = a + b;
function Bit#(8) sub8(Bit#(8) a, Bit#(8) b) = a - b;

// fold builds a balanced tree at a fixed length; a chain would give another
// value for a function that is not associative (G0129)
interface BadFoldIfc#(numeric type n);
   method Bit#(8) run(Vector#(n, Bit#(8)) v);
endinterface

module mkBadFoldTree(BadFoldIfc#(n))
   provisos (Add#(1, _n, n));
   method Bit#(8) run(Vector#(n, Bit#(8)) v) = fold(sub8, v);
endmodule

// A static index that the provisos do not bound (G0129)
module mkBadStaticSel(BadFoldIfc#(n))
   provisos (Add#(1, _n, n));
   method Bit#(8) run(Vector#(n, Bit#(8)) v) = v[3];
endmodule

interface BadUpdIfc#(numeric type n);
   method Vector#(n, Bit#(8)) run(Vector#(n, Bit#(8)) v, Bit#(8) x);
endinterface

module mkBadStaticUpd(BadUpdIfc#(n))
   provisos (Add#(1, _n, n));
   method Vector#(n, Bit#(8)) run(Vector#(n, Bit#(8)) v, Bit#(8) x);
      Vector#(n, Bit#(8)) v1 = v;
      v1[5] = x;
      return v1;
   endmethod
endmodule

// The same accesses with a proviso that bounds the length are accepted
module mkOkStaticSelUpd(BadUpdIfc#(n))
   provisos (Add#(6, _n, n));
   method Vector#(n, Bit#(8)) run(Vector#(n, Bit#(8)) v, Bit#(8) x);
      Vector#(n, Bit#(8)) v1 = v;
      v1[5] = x + v[3];
      return v1;
   endmethod
endmodule

// An index equal to the length is out of range at every instance (S0015)
module mkBadSelAtLen(BadFoldIfc#(n))
   provisos (Add#(1, _n, n));
   method Bit#(8) run(Vector#(n, Bit#(8)) v) = v[valueOf(n)];
endmodule

// takeAt with a start that is not provably in range (G0129)
interface BadTakeAtIfc#(numeric type n, numeric type m);
   method Vector#(m, Bit#(8)) run(Vector#(n, Bit#(8)) v);
endinterface

module mkBadTakeAt(BadTakeAtIfc#(n, m))
   provisos (Add#(m, k, n), Add#(1, _a, m));
   method Vector#(m, Bit#(8)) run(Vector#(n, Bit#(8)) v) = takeAt(2, v);
endmodule

// A fold without a seed over an array whose length can be zero (G0129)
interface BadWidthIfc#(numeric type w);
   method Bit#(8) run(Bit#(w) x);
endinterface

module mkBadSeedlessFold(BadWidthIfc#(w))
   provisos (Add#(1, _w, w));
   method Bit#(8) run(Bit#(w) x);
      Array#(Bit#(8)) a = primArrayNew(valueOf(TLog#(w)), 8'h5a);
      return Array::foldl1(add8, a) + zeroExtend(x[0]);
   endmethod
endmodule

// rotateBy recurses over the stage number (G0129)
interface BadRotIfc#(numeric type n);
   method Vector#(n, Bit#(8)) run(Vector#(n, Bit#(8)) v, UInt#(TLog#(n)) k);
endinterface

module mkBadRotateBy(BadRotIfc#(n))
   provisos (Add#(2, _n, n));
   method Vector#(n, Bit#(8)) run(Vector#(n, Bit#(8)) v, UInt#(TLog#(n)) k) = rotateBy(v, k);
endmodule

// Library functions that are built by recursion over the length (G0129)
module mkBadMapAccumL(BadFoldIfc#(n))
   provisos (Add#(1, _n, n));
   method Bit#(8) run(Vector#(n, Bit#(8)) v);
      function Tuple2#(Bit#(8), Bit#(8)) st(Bit#(8) acc, Bit#(8) x) = tuple2(acc + x, acc ^ x);
      match {.s, .ys} = mapAccumL(st, 0, v);
      return s + foldl(add8, 0, ys);
   endmethod
endmodule

module mkBadMapAccumR(BadFoldIfc#(n))
   provisos (Add#(1, _n, n));
   method Bit#(8) run(Vector#(n, Bit#(8)) v);
      function Tuple2#(Bit#(8), Bit#(8)) st(Bit#(8) acc, Bit#(8) x) = tuple2(acc + x, acc ^ x);
      match {.s, .ys} = mapAccumR(st, 0, v);
      return s + foldl(add8, 0, ys);
   endmethod
endmodule

interface BadPairsIfc#(numeric type n);
   method Vector#(TDiv#(n, 2), Bit#(8)) run(Vector#(n, Bit#(8)) v);
endinterface

module mkBadMapPairs(BadPairsIfc#(n))
   provisos (Add#(2, _n, n));
   function Bit#(8) same(Bit#(8) a) = a;
   method Vector#(TDiv#(n, 2), Bit#(8)) run(Vector#(n, Bit#(8)) v) = mapPairs(add8, same, v);
endmodule

module mkBadToList(BadFoldIfc#(n))
   provisos (Add#(1, _n, n));
   method Bit#(8) run(Vector#(n, Bit#(8)) v);
      Vector#(n, Bit#(8)) w = toVector(toList(v));
      return foldl(add8, 0, w);
   endmethod
endmodule

// A loop whose length depends on the position in an enclosing loop (G0129)
interface BadDepLenIfc#(numeric type n);
   method Vector#(n, Bit#(8)) run();
endinterface

module mkBadDepLen(BadDepLenIfc#(n))
   provisos (Add#(1, _n, n));
   method Vector#(n, Bit#(8)) run();
      function Bit#(8) f(Integer i);
         Array#(Bit#(8)) a = primArrayNew(i + 1, 8'h01);
         return Array::foldl(add8, 0, a);
      endfunction
      return genWith(f);
   endmethod
endmodule

// A value computed by a loop as the parameter of an instance (G0129); as a
// register reset value it is supported
interface BadGetIfc;
   method Bit#(8) get();
endinterface

(* synthesize *)
module mkBadLoopParamChild#(parameter Bit#(8) p)(BadGetIfc);
   method Bit#(8) get() = p;
endmodule

interface BadGetNIfc#(numeric type n);
   method Bit#(8) get();
endinterface

module mkBadLoopParam(BadGetNIfc#(n))
   provisos (Add#(1, _n, n));
   Vector#(n, Bit#(8)) ks = genWith(fromInteger);
   BadGetIfc c <- mkBadLoopParamChild(foldl(add8, 8'h05, ks));
   method Bit#(8) get() = c.get;
endmodule
