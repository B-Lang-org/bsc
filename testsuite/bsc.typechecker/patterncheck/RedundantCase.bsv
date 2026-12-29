typedef union tagged {
   void Red;
   Bit#(8) Green;
   Bool Blue;
} Color deriving (Bits, Eq);

// the second Red arm can never match
function Bit#(8) dupRed(Color c);
   return (case (c) matches
              tagged Red: 0;
              tagged Red: 1;
              default: 2;
           endcase);
endfunction

typedef union tagged {
   Bit#(8) Only;
} Single deriving (Bits, Eq);

// the default arm can never match: a type's only constructor is matched
// without a tag test, so it covers every value
function Bit#(8) deadDefault(Single s);
   return (case (s) matches
              tagged Only .x: x;
              default: 2;
           endcase);
endfunction

// the default arm can match (an unused tag encoding, or an undefined
// value, fails every tag test), so it is not reported
function Bit#(8) liveDefault(Color c);
   return (case (c) matches
              tagged Red: 0;
              tagged Green .g: g;
              tagged Blue .b: 1;
              default: 2;
           endcase);
endfunction

// an arm after a wildcard can never match
function Bit#(8) afterWild(Color c);
   return (case (c) matches
              .*: 0;
              tagged Red: 1;
           endcase);
endfunction
