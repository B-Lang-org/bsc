// Size-parameterized modules whose widths are equal only by the numeric
// provisos, whose size parameter is fixed or forced to zero by a proviso,
// or whose numeric type variable is not in the width of any port.  The
// expected output is the output of the same design with the modules inlined.

// lw and TLog#(TSub#(k, 4)) are two names of one width
interface EqNormIfc#(numeric type w);
   method Bit#(8) get;
   method Action put(Bit#(8) x);
   method Bit#(w) wide;
endinterface

(* synthesize *)
module mkEqNorm (EqNormIfc#(w))
   provisos (Add#(w, 4, k), Log#(TSub#(k, 4), lw), Add#(1, a__, lw),
             Add#(lw, b__, 8), Add#(TLog#(TSub#(k, 4)), c__, 8));
   Reg#(Bit#(lw)) r <- mkReg(0);
   Reg#(Bit#(TLog#(TSub#(k, 4)))) r2 <- mkReg(0);
   rule copy;
      r2 <= r;
   endrule
   method get = zeroExtend(r2);
   method Action put(Bit#(8) x);
      r <= truncate(x);
   endmethod
   method wide = 0;
endmodule

// a + b and c + d are one width; three of the four are parameters
interface EqSumIfc#(numeric type a, numeric type b, numeric type c, numeric type d);
   method Bit#(TAdd#(a, b)) mix(Bit#(a) x, Bit#(b) y, Bit#(c) z, Bit#(d) v);
endinterface

(* synthesize *)
module mkEqSum (EqSumIfc#(a, b, c, d)) provisos (Add#(a, b, ab), Add#(c, d, ab));
   method Bit#(TAdd#(a, b)) mix(Bit#(a) x, Bit#(b) y, Bit#(c) z, Bit#(d) v);
      Bit#(ab) p = { x, y };
      Bit#(ab) q = { z, v };
      return p ^ q;
   endmethod
endmodule

// a + b is the constant 8; one of the two is a parameter
interface FixSumIfc#(numeric type a, numeric type b);
   method Bit#(8) cat2(Bit#(a) x, Bit#(b) y);
endinterface

(* synthesize *)
module mkFixSum (FixSumIfc#(a, b)) provisos (Add#(a, b, 8));
   method Bit#(8) cat2(Bit#(a) x, Bit#(b) y) = { x, y };
endmodule

// The proviso allows only w = 0
interface ZeroOnlyIfc#(numeric type w);
   method Bit#(TAdd#(w, 1)) val;
   method Bit#(8) tag;
endinterface

(* synthesize *)
module mkZeroOnly (ZeroOnlyIfc#(w)) provisos (Add#(w, k, 0));
   method val = 0;
   method tag = (valueOf(w) == 0) ? 8'hAA : 8'h55;
endmodule

// The size parameter is only in the width of a module argument
typedef struct {
   Bit#(w) data;
   Bit#(8) tag;
} PktOnly#(numeric type w) deriving (Bits, Eq);

interface TagIfc;
   method Bit#(8) readTag();
endinterface

(* synthesize *)
module mkStructOnly#(PktOnly#(w) p) (TagIfc);
   method Bit#(8) readTag() = p.tag;
endmodule

// n is in the type of an argument, not in its width; a proviso gives n
typedef struct {
   Bit#(8) x;
} ArgTag#(numeric type n) deriving (Bits);

interface ArgVarIfc#(numeric type w);
   method Bit#(w) val;
   method Bit#(8) nval;
endinterface

(* synthesize *)
module mkArgVar#(ArgTag#(n) p) (ArgVarIfc#(w)) provisos (Add#(n, 1, w));
   method val = fromInteger(valueOf(n));
   method nval = p.x + fromInteger(valueOf(n));
endmodule

// The width of the argument comes from a Bits instance with a proviso
typedef struct { Bit#(w) a; } Wide#(numeric type w);

instance Bits#(Wide#(w), sz) provisos (Add#(sz, 1, w));
   function Bit#(sz) pack(Wide#(w) x) = truncate(x.a);
   function Wide#(w) unpack(Bit#(sz) b) = Wide { a: zeroExtend(b) };
endinstance

interface InstWidthIfc#(numeric type w);
   method Bit#(w) val;
endinterface

(* synthesize *)
module mkInstWidth#(Wide#(w) x) (InstWidthIfc#(w)) provisos (Add#(sz, 1, w));
   method val = x.a;
endmodule

(* synthesize *)
module sysProvisoWidthsBSV (Empty);
   EqNormIfc#(16) n16 <- mkEqNorm;
   EqSumIfc#(3, 5, 6, 2) e1 <- mkEqSum;
   EqSumIfc#(1, 9, 5, 5) e2 <- mkEqSum;
   FixSumIfc#(3, 5) f1 <- mkFixSum;
   FixSumIfc#(7, 1) f2 <- mkFixSum;
   ZeroOnlyIfc#(0) z <- mkZeroOnly;
   PktOnly#(12) pk = PktOnly { data: 12'hABC, tag: 8'h5A };
   TagIfc so <- mkStructOnly(pk);
   ArgTag#(11) a11 = ArgTag { x: 8'h5a };
   ArgVarIfc#(12) av <- mkArgVar(a11);
   InstWidthIfc#(8) iw <- mkInstWidth(Wide { a: 8'h5a });
   Reg#(Bit#(2)) step <- mkReg(0);
   rule s0 (step == 0);
      n16.put(8'hfb);
      step <= 1;
   endrule
   rule s1 (step == 1);
      step <= 2;
   endrule
   rule s2 (step == 2);
      $display("norm=%h eq=%h,%h fix=%h,%h", n16.get, e1.mix(3'h5, 5'h13, 6'h2a, 2'h1), e2.mix(1'h1, 9'h155, 5'h0f, 5'h11), f1.cat2(3'h5, 5'h13), f2.cat2(7'h55, 1'h1));
      $display("zero=%h struct=%h argvar=%h,%0d inst=%h", z.tag, so.readTag, av.val, av.nval, iw.val);
      $finish(0);
   endrule
endmodule
