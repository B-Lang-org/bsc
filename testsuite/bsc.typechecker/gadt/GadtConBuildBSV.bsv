import GadtConBuild::*;

// Verify constructing Classic data ... where constructors from BSV,
// including multi-argument refining constructors via tagged K { _1: ..., _2: ... }.
Expr#(Bool) bsvBool = tagged LitBool True;
Expr#(UInt#(8)) bsvAdd = tagged AddUInt { _1: tagged Plain 3, _2: tagged Plain 4 };
AnyBits bsvAny = tagged MkAnyBits 8'h2A;
