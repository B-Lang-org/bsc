package JoinCtxs_MultiRow;

typeclass C3#(type a, type b, type c)
   dependencies ((a, b) determines c, (a, c) determines b, (b, c) determines a);
   function c op3(a x, b y);
endtypeclass

instance C3#(Bool, Bool, Bool);
   function op3(x, y) = x && y;
endinstance

// equal predicates (empty unifier) mixed with predicates whose third
// argument is a fresh variable (non-empty unifier) in the same group
function Bool f(a x, b y) provisos (C3#(a, b, c), Eq#(c));
   let r1 = op3(x, y);
   c   r2 = op3(x, y);
   let r3 = op3(x, y);
   c   r4 = op3(x, y);
   let r5 = op3(x, y);
   c   r6 = op3(x, y);
   return (r1 == r2) && (r3 == r4) && (r5 == r6) && (r2 == r6);
endfunction

// the same without provisos
function Bool g(a x, b y, c z);
   let r1 = op3(x, y);
   c   r2 = op3(x, y);
   let r3 = op3(x, y);
   c   r4 = op3(x, y);
   Bool ok = (r1 == z) && (r3 == z);
   return ok && (r2 == r4);
endfunction

endpackage
