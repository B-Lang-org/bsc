// Symbolic Integer expressions that must be rejected when the module is
// compiled:
//   - an operand outside the domain of its operation for every size that the
//     provisos allow: a zero divisor (G0059), a non-positive log2 operand
//     (G0085), a negative exponent (G0060)
//   - a power that is not supported: a base other than 2 with a symbolic
//     exponent, and a constant exponent above 16 (G0013)
//   - a comparison of a value that has no bound (G0129)

interface DomIfc#(numeric type a, numeric type b);
   method Bit#(16) val;
endinterface

// a == b follows only from the two provisos together
module mkBadSolverDivZero(DomIfc#(a, b))
   provisos (Add#(a, x, b), Add#(b, y, a));
   method val = fromInteger(quot(100, valueOf(a) - valueOf(b)));
endmodule

module mkBadLogNonPos(DomIfc#(a, b))
   provisos (Add#(4, x, a));
   method val = fromInteger(log2(4 - valueOf(a)));
endmodule

module mkBadExpNegLit(DomIfc#(a, b));
   method val = fromInteger(valueOf(a) ** (-1));
endmodule

module mkBadExpNegSym(DomIfc#(a, b));
   method val = fromInteger(2 ** (0 - 1 - valueOf(a)));
endmodule

module mkBadExpBase3(DomIfc#(a, b));
   method val = fromInteger(3 ** valueOf(a));
endmodule

module mkBadExpPow17(DomIfc#(a, b));
   method val = fromInteger(valueOf(a) ** 17);
endmodule

module mkBadUnboundedCmp(DomIfc#(a, b));
   method val = ((2 ** (valueOf(a) - 2)) > 1000) ? 1 : 0;
endmodule
