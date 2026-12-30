package GivenWins;

// A given must be used before any instance of its class: each function
// below would return 0 (the catch-all instance) if its given were not
// found.  The given is found directly, through a superclass, as the
// second given, and from the enclosing definition.

import Assert::*;

typeclass Val#(type a);
   function Integer val(a x);
endtypeclass

typeclass Sub#(type a) provisos (Val#(a));
   function Integer sub(a x);
endtypeclass

instance Val#(a);
   function Integer val(a x) = 0;
endinstance

typedef struct { Bool b; } T;

instance Val#(T);
   function Integer val(T x) = 7;
endinstance

instance Sub#(T);
   function Integer sub(T x) = 1;
endinstance

function Integer fDirect(a x) provisos (Val#(a)) = val(x);

function Integer fSuper(a x) provisos (Sub#(a)) = val(x);

function Integer fSecond(b y, a x) provisos (Eq#(b), Val#(a)) = val(x);

function Integer fOuter(a x) provisos (Val#(a));
   function Integer g(b y) provisos (Eq#(b)) = val(x);
   return g(True);
endfunction

(* synthesize *)
module sysGivenWins();
   T t = T { b: True };
   staticAssert(fDirect(t) == 7, "direct given");
   staticAssert(fSuper(t) == 7, "given through a superclass");
   staticAssert(fSecond(False, t) == 7, "second given");
   staticAssert(fOuter(t) == 7, "given of the enclosing definition");
endmodule

endpackage
