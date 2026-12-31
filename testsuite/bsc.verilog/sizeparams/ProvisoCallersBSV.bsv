// Callers of size-parameterized modules with numeric provisos: a
// size-parameterized parent of such a module, without and with a proviso of
// its own; a module whose proviso is only a lower bound of its width; and
// NumEq# between the parameters of an interface.  In mkEqTwice no side of
// the NumEq# proviso is a variable, so the proviso is solved when the module
// is elaborated: b is not a parameter of the Verilog module.

interface CatIfc#(numeric type w, numeric type k);
   method Bit#(w) hi(Bit#(k) x);
endinterface

(* synthesize *)
module mkCatChild (CatIfc#(w, k)) provisos (Add#(k, 4, w));
   method hi(x) = {x, 4'hA};
endmodule

interface CatParentIfc#(numeric type n);
   method Bit#(TAdd#(n, 4)) f(Bit#(n) x);
endinterface

(* synthesize *)
module mkCatParent (CatParentIfc#(n));
   CatIfc#(TAdd#(n, 4), n) c <- mkCatChild;
   method f(x) = c.hi(x);
endmodule

interface CatParent2Ifc#(numeric type n, numeric type m);
   method Bit#(m) f(Bit#(n) x);
endinterface

(* synthesize *)
module mkCatParent2 (CatParent2Ifc#(n, m)) provisos (Add#(n, 4, m));
   CatIfc#(m, n) c <- mkCatChild;
   method f(x) = c.hi(x);
endmodule

interface NarrowIfc#(numeric type w);
   method Bit#(TSub#(w, 1)) narrow(Bit#(w) x);
endinterface

(* synthesize *)
module mkNarrow (NarrowIfc#(w)) provisos (Add#(1, a__, w));
   method Bit#(TSub#(w, 1)) narrow(Bit#(w) x) = truncate(x);
endmodule

interface SameIfc#(numeric type a, numeric type b);
   method Bit#(a) f(Bit#(b) x);
endinterface

(* synthesize *)
module mkSame (SameIfc#(a, b)) provisos (NumEq#(a, b));
   method f(x) = ~x;
endmodule

interface PlusTwoIfc#(numeric type a, numeric type b);
   method Bit#(a) g(Bit#(b) x);
endinterface

(* synthesize *)
module mkPlusTwo (PlusTwoIfc#(a, b)) provisos (NumEq#(a, TAdd#(b, 2)));
   method g(x) = {x, 2'b01};
endmodule

interface EqTwiceIfc#(numeric type a, numeric type b, numeric type c);
   method Bit#(TAdd#(a, b)) e(Bit#(a) x, Bit#(b) y);
   method Bit#(c) h(Bit#(c) z);
   method Bit#(8) n;
endinterface

(* synthesize *)
module mkEqTwice (EqTwiceIfc#(a, b, c)) provisos (NumEq#(TAdd#(a, b), TMul#(c, 2)));
   method e(x, y) = {x, y};
   method h(z) = ~z;
   method n = fromInteger(valueOf(c));
endmodule

(* synthesize *)
module sysProvisoCallersBSV (Empty);
   CatParentIfc#(8) p <- mkCatParent;
   CatParent2Ifc#(12, 16) q <- mkCatParent2;
   NarrowIfc#(8) a <- mkNarrow;
   NarrowIfc#(5) c <- mkNarrow;
   SameIfc#(8, 8) s <- mkSame;
   PlusTwoIfc#(10, 8) t <- mkPlusTwo;
   EqTwiceIfc#(3, 5, 4) u <- mkEqTwice;
   EqTwiceIfc#(6, 6, 6) v <- mkEqTwice;
   rule r;
      $display("p=%h q=%h", p.f(8'h5c), q.f(12'h3c1));
      $display("a=%h c=%h", a.narrow(8'hF3), c.narrow(5'h1e));
      $display("f=%h g=%h", s.f(8'h0f), t.g(8'hc3));
      $display("e=%h h=%h n=%0d", u.e(3'h5, 5'h1c), u.h(4'h3), u.n);
      $display("e=%h h=%h n=%0d", v.e(6'h2a, 6'h15), v.h(6'h0f), v.n);
      $finish(0);
   endrule
endmodule
