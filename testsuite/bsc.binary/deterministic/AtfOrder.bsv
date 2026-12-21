package AtfOrder;

// The associated type function cache of this package (SizeOf of the
// Vector and struct types) is a Map keyed by interned identifiers.
import Vector::*;

typedef struct { Bit#(4) a; Bit#(4) b; } S deriving (Bits, Eq);
typedef struct { Bit#(3) c; Bool d; } T deriving (Bits, Eq, Bounded);

function Bool f(S x, S y, T u, T v) = pack(x) == pack(y) && x == y && u == v && pack(u) != 0 && u != maxBound;
function Bit#(16) g(Vector#(2,S) xs) = pack(xs);

endpackage
