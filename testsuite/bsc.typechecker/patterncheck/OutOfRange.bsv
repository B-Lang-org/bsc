// A literal pattern outside the type's domain is only diagnosed at
// elaboration; the checker must abandon the analysis rather than
// draw wrong conclusions from it.
function Bit#(2) f(Bit#(1) x);
   return (case (x) matches
              0: 2'd1;
              1: 2'd2;
              5: 2'd3;
           endcase);
endfunction

function Bit#(2) g(Bit#(1) x);
   return (case (x) matches
              0: 2'd0;
              5: 2'd1;
              .*: 2'd2;
           endcase);
endfunction

// widths too large to enumerate are treated as unbounded (and must
// not blow up compile time building a 2^n-sized domain)
function Bit#(2) h(Bit#(1000000) x);
   return (case (x) matches
              0: 2'd1;
              .*: 2'd2;
           endcase);
endfunction

// negative literals are not valid for UInt: the analysis is abandoned
// (elaborating such a match would report an invalid literal), so the
// arm for 3 is not reported as one that can never match
function Bit#(2) negUInt(UInt#(2) x);
   return (case (x) matches
              -1: 0;
              3: 1;
              .*: 2;
           endcase);
endfunction

// the same at a width that is not enumerated
function Bit#(2) negUIntWide(UInt#(65) x);
   return (case (x) matches
              -1: 0;
              -1: 1;
              .*: 2;
           endcase);
endfunction

// nor is a literal below -2^(n-1) valid for Bit#(n): -3 is not 1
function Bit#(2) negBit(Bit#(2) x);
   return (case (x) matches
              -3: 0;
              1: 1;
              .*: 2;
           endcase);
endfunction
