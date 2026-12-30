package AmbigTCon_Synonym;

// The type function is applied to a type synonym
typedef 8 MyWidth;

function Bit#(TDiv#(u, MyWidth)) bar() provisos (Bits#(b, u));
   return 0;
endfunction

endpackage
