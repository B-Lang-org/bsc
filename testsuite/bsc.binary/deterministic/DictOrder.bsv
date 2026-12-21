package DictOrder;

// Several definitions need independent dictionaries, e.g. Literal for
// Bit#(8) and for UInt#(8) in f4. The type checker binds them in an order
// that came from the interning order of their names.
import Vector::*;

typedef struct { Bit#(4) a; Int#(4) b; } S deriving (Bits, Eq, Bounded, FShow);
typedef enum { X, Y, Z } E deriving (Bits, Eq, Bounded, FShow);
typedef struct { E e; UInt#(3) u; } T deriving (Bits, Eq, FShow);

function Bool f1(S x, E y, T z) = x == unpack(0) && y != maxBound && z == unpack(pack(z));
function Fmt f2(S x, E y, T z, Vector#(2,S) v) = $format(fshow(x), fshow(y), fshow(z), fshow(v));
function Bit#(32) f3(Vector#(2,S) v, Vector#(3,E) w, T t, UInt#(8) n) = zeroExtend(pack(v)) ^ zeroExtend(pack(w)) ^ zeroExtend(pack(t)) ^ zeroExtend(pack(n + 1));
function Bool f4(Int#(8) a, UInt#(8) b, Bit#(8) c) = a < 3 && b > 4 && c != 5 && (a + 1) == unpack(c);

module mkDictOrder(Empty);
   Reg#(S) rs <- mkReg(unpack(0));
   Reg#(E) re <- mkReg(X);
   Reg#(T) rt <- mkRegU;
   Reg#(Vector#(2,S)) rv <- mkRegU;
   rule go (f1(rs, re, rt) && f4(1, 2, 3));
      $display(f2(rs, re, rt, rv), f3(rv, replicate(Y), rt, 7));
   endrule
endmodule

endpackage
