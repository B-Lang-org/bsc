package RefusedEntry;

// f0 records the dictionary for Bits#(P, 3) in the package pool.  Under
// the proviso of g1 to g10 the entry of the pool is not used, because
// the proviso could answer the Add goal of the recorded derivation.
// After eight refusals the entry is no longer tested.

typedef Tuple2#(Bit#(2), Bool) P;

function Bit#(3) f0(P x) = pack(x);

function Bit#(3) g1(P x, Bit#(TAdd#(1, m)) y) provisos (Add#(TAdd#(1, m), 3, k)) = pack(x);
function Bit#(3) g2(P x, Bit#(TAdd#(1, m)) y) provisos (Add#(TAdd#(1, m), 3, k)) = pack(x);
function Bit#(3) g3(P x, Bit#(TAdd#(1, m)) y) provisos (Add#(TAdd#(1, m), 3, k)) = pack(x);
function Bit#(3) g4(P x, Bit#(TAdd#(1, m)) y) provisos (Add#(TAdd#(1, m), 3, k)) = pack(x);
function Bit#(3) g5(P x, Bit#(TAdd#(1, m)) y) provisos (Add#(TAdd#(1, m), 3, k)) = pack(x);
function Bit#(3) g6(P x, Bit#(TAdd#(1, m)) y) provisos (Add#(TAdd#(1, m), 3, k)) = pack(x);
function Bit#(3) g7(P x, Bit#(TAdd#(1, m)) y) provisos (Add#(TAdd#(1, m), 3, k)) = pack(x);
function Bit#(3) g8(P x, Bit#(TAdd#(1, m)) y) provisos (Add#(TAdd#(1, m), 3, k)) = pack(x);
function Bit#(3) g9(P x, Bit#(TAdd#(1, m)) y) provisos (Add#(TAdd#(1, m), 3, k)) = pack(x);
function Bit#(3) g10(P x, Bit#(TAdd#(1, m)) y) provisos (Add#(TAdd#(1, m), 3, k)) = pack(x);

endpackage
