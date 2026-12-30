package NegLitSpelling;

// NegLitSpellingCase.bsvh is expanded twice in each function, so its two
// case expressions and their patterns share their positions.  The minus
// sign is in the include file and the digits come from a macro.

// Both expansions spell the literal the same way.  -2'd1 is 3 at UInt#(2),
// so the arm for 3 can never match in either expression.
function Tuple2#(Bool, Bool) sameSpelling(UInt#(2) x);
   return tuple2(
`define NEG_MAG 2'd1
`include "NegLitSpellingCase.bsvh"
      ,
`include "NegLitSpellingCase.bsvh"
   );
endfunction
`undef NEG_MAG

// The expansions differ in the width of the literal alone.  The unsized
// -1 is not a UInt#(2) value, so what holds for one expression does not
// hold for the other, and neither is checked.
function Tuple2#(Bool, Bool) twoSpellings(UInt#(2) x);
   return tuple2(
`define NEG_MAG 2'd1
`include "NegLitSpellingCase.bsvh"
      ,
`undef NEG_MAG
`define NEG_MAG 1
`include "NegLitSpellingCase.bsvh"
   );
endfunction

endpackage
