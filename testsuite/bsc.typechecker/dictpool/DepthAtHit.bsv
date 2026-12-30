package DepthAtHit;

typedef Maybe#(Maybe#(Maybe#(Maybe#(Maybe#(Maybe#(Bool)))))) Inner;
typedef Maybe#(Maybe#(Maybe#(Maybe#(Maybe#(Maybe#(Inner)))))) Outer;

// Records the derivation of Bits#(Inner, 7).
function Bit#(7) f1(Inner v) = pack(v);

// Reaches Bits#(Inner, n) six levels down, where the recorded derivation
// no longer fits under the stack limit of the test.
function Bit#(13) f2(Outer v) = pack(v);

endpackage
