package HitUnderProviso;

// The recorded derivation of Bits#(P, 3) solved an Add predicate.  The
// third function has an Add proviso of its own, which could answer such
// a predicate there, so the pool refuses to answer Bits#(P, 3) and the
// dictionary is derived again.  The two dictionaries that it needs
// still come from the pool.

typedef Tuple2#(Bit#(2), Bool) P;

function Bit#(3) pack1(P x) = pack(x);

function Bit#(3) pack2(P x) = pack(x);

function Bit#(k) packUnder(P x, Bit#(TAdd#(1, m)) y)
   provisos (Add#(TAdd#(1, m), 3, k));
   return {y, pack(x)};
endfunction

endpackage
