package SameProgram;

// The second field of L1, and the second use of L2, ask for a dictionary
// that the package has already derived.  f5 uses FShow#(L0) on its own
// and again inside the derivation of FShow#(L1).  The typechecked
// program is compared with and without the package pool.

typedef struct { a x; b y; } Box2#(type a, type b) deriving (Bits, Eq, FShow);

typedef Box2#(UInt#(8), Bool) L0;
typedef Box2#(L0, L0) L1;
typedef Box2#(L1, L1) L2;

function Bit#(36) f1(L2 v) = pack(v);

function Bool f2(L2 v, L2 w) = v == w && pack(v) == pack(w);

function L1 f3(Bit#(18) b) = unpack(b);

function Fmt f4(L1 v) = fshow(v);

function Fmt f5(L0 a, L1 v) = fshow(a) + fshow(v);

endpackage
