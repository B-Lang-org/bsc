// Negated sized literal patterns.  A sized literal gives the bits of its
// value, so -2'd1 is the bit pattern 2'b11 at Bit, UInt and Int.

// all four values of Int#(2)
function Bit#(2) allInt(Int#(2) x);
   return (case (x) matches
              -2'd2: 0;
              -2'd1: 1;
              2'd0: 2;
              2'd1: 3;
           endcase);
endfunction

// -2 after -2'd2 can never match
function Bit#(2) dupInt(Int#(2) x);
   return (case (x) matches
              -2'd2: 0;
              -2: 1;
              default: 2;
           endcase);
endfunction

// on UInt#(2), -2'd1 is 3
function Bit#(2) dupUInt(UInt#(2) x);
   return (case (x) matches
              -2'd1: 0;
              2'd3: 1;
              default: 2;
           endcase);
endfunction

// 0, 1 and 2 are missing
function Bit#(2) missingUInt(UInt#(2) x);
   return (case (x) matches
              -2'd1: 3;
           endcase);
endfunction
