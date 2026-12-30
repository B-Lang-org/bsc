package AmbigTCon_SynonymATF;

// An associated type is applied to a type synonym
typedef Bit#(8) MyByte;

typeclass C#(type a, type b, type c) dependencies ((a, b) determines c);
   type MyATF#(type a, type b) = c;
endtypeclass

function MyATF#(MyByte, u) foo() provisos (Bits#(u, 8));
   return ?;
endfunction

endpackage
