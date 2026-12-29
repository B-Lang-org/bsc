typedef enum { A, B, C } Abc deriving (Bits, Eq);

// Several valuations of the guard variables leave the same pattern
// unmatched.  It is listed once.
function Bit#(1) twoGuards(Abc x, Bool g, Bool h);
   return (case (x) matches
              .* &&& (g && h): 1;
           endcase);
endfunction

function Bit#(1) guardsAndMissing(Abc x, Bool g, Bool h, Bool k);
   return (case (x) matches
              A &&& (g && h && k): 1;
              B: 0;
           endcase);
endfunction
