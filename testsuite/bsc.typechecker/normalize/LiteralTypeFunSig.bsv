package LiteralTypeFunSig;

// The signature of a definition is listed with the literal
// applications of numeric type functions folded.

function Bit#(TAdd#(1,2)) fn(Bit#(TSub#(9,4)) x) = truncate(x);

endpackage
