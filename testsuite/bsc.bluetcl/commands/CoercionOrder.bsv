package CoercionOrder;

// Another type with the base name TaggedPayload. A session that loads this
// package first meets that name before the name Nibbles.
typedef struct {
    Bit#(8) whole;
} TaggedPayload deriving (Bits, Eq);

endpackage
