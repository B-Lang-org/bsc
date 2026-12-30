package TypeEqEnclosingNoEqNegBSV;

typedef struct { } EnclTag;

typeclass Marker#(type a);
   function Bit#(8) mark(a x);
endtypeclass

typeclass Rel#(type a, numeric type n) dependencies (a determines n);
endtypeclass

// A nested function does not use the provisos of the enclosing function,
// whatever classes those provisos name.  Only a TypeEq proviso makes the
// enclosing provisos available.
function Bit#(8) useOuter(Bit#(1) u) provisos (Marker#(EnclTag), Rel#(EnclTag, 16));
   function Bit#(8) inner(Bit#(1) v);
      EnclTag t = ?;
      return mark(t);
   endfunction
   return inner(u);
endfunction

endpackage
