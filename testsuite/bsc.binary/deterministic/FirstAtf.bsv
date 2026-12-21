package FirstAtf;

// Parsed first, this package interns identifiers before AtfOrder.
typedef struct { Bit#(2) z; } Z deriving (Bits, Eq, Bounded);
function Bool h(Z a, Z b) = a == b && a != maxBound;

endpackage
