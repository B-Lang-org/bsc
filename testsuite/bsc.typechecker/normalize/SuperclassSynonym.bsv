package SuperclassSynonym;

// The superclass of E is written with a synonym.  D has no instance, so
// the proviso D#(Bit#(8)) of the call to dv can only be met through the
// superclass of the given E#(t).

typedef Bit#(8) Byte;

typeclass D#(type t);
   function Integer dv(t x);
endtypeclass

typeclass E#(type t) provisos (D#(Byte));
   function Integer ev(t x);
endtypeclass

function Integer g(t x) provisos (E#(t));
   Bit#(8) z = 0;
   return dv(z);
endfunction

endpackage
