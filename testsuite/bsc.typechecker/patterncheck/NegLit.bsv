// negative literal patterns: the minus sign is part of the literal,
// as in expressions; on Bit#(n) a negative literal wraps around

// all four values of Int#(2): exhaustive
function Bit#(2) allInt(Int#(2) x);
   return (case (x) matches
              -2: 0;
              -1: 1;
              0: 2;
              1: 3;
           endcase);
endfunction

// missing -2
function Bit#(2) missingNeg(Int#(2) x);
   return (case (x) matches
              -1: 1;
              0: 2;
              1: 3;
           endcase);
endfunction

// -1 can never match after all values are covered positionally
function Bit#(2) dupNeg(Int#(2) x);
   return (case (x) matches
              -2: 0;
              -1: 1;
              0: 2;
              1: 3;
              -1: 1;
           endcase);
endfunction

// on Bit#(2), -1 wraps to 3: together with 0..2 this is exhaustive
function Bit#(2) wrapNeg(Bit#(2) x);
   return (case (x) matches
              0: 0;
              1: 1;
              2: 2;
              -1: 3;
           endcase);
endfunction

// ... and 3 after -1 can never match
function Bit#(2) wrapDup(Bit#(2) x);
   return (case (x) matches
              -1: 3;
              3: 0;
              default: 1;
           endcase);
endfunction

// the same at widths 64 and 65, the widest literal domain that is
// enumerated and the first that is not
function Bit#(2) wrapDup64(Bit#(64) x);
   return (case (x) matches
              -1: 0;
              64'hffffffffffffffff: 1;
              default: 2;
           endcase);
endfunction

function Bit#(2) wrapDup65(Bit#(65) x);
   return (case (x) matches
              -1: 0;
              65'h1ffffffffffffffff: 1;
              default: 2;
           endcase);
endfunction

// and at a width far beyond any that is enumerated
function Bit#(2) wrapDupMillion(Bit#(1000000) x);
   return (case (x) matches
              -1: 0;
              -1: 1;
              default: 2;
           endcase);
endfunction

// -0 is 0, which UInt takes: the second arm can never match
function Bit#(2) negZero(UInt#(2) x);
   return (case (x) matches
              -0: 0;
              0: 1;
              default: 2;
           endcase);
endfunction
