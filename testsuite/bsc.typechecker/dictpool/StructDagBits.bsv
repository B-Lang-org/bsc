package StructDagBits;

// Each level uses the Bits dictionary of the level below twice, and the
// package pool answers the second use.  What the pool records for a
// level must not hold the results of the levels below more than once.

typedef struct { a x; b y; } Box2#(type a, type b) deriving (Bits);

typedef Box2#(Bit#(1), Bit#(1)) L0;
typedef Box2#(L0, L0) L1;
typedef Box2#(L1, L1) L2;
typedef Box2#(L2, L2) L3;
typedef Box2#(L3, L3) L4;
typedef Box2#(L4, L4) L5;
typedef Box2#(L5, L5) L6;
typedef Box2#(L6, L6) L7;
typedef Box2#(L7, L7) L8;
typedef Box2#(L8, L8) L9;
typedef Box2#(L9, L9) L10;

function Bit#(2048) packAll(L10 x) = pack(x);

endpackage
