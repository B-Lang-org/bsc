package InstHeadDropsNumVar;

// The parameter that the synonym ignores is numeric, and the method
// reads its value.  Nothing at a use site determines it, so the use is
// an error, also when the caller has a numeric variable of that name.

typedef Bit#(8) PhN#(numeric type n);

typeclass C#(type t);
   function Integer cv(t x);
endtypeclass

instance C#(PhN#(n));
   function Integer cv(Bit#(8) x) = valueOf(n);
endinstance

function Integer f(Bit#(n) y, Bit#(8) x) = cv(x);

endpackage
