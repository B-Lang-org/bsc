package IncoherentSkippedInstance;

// The use in "doublePick" skips the first instance, which unifies
// with the wanted predicate but does not match it.  The second
// instance is therefore an incoherent match, and it is used only if
// its whole context is discharged at once.  Its proviso
// Add#(n, n, m) can only be proven by the SAT solver, from the given
// Mul#(n, 2, m).  If it is not proven there, the third instance is
// taken, and its result type Bit#(n) is not the Bit#(m) of the
// signature.

typeclass incoherent Pick#(type a, type b) dependencies (a determines b);
   function b pick(a x);
endtypeclass

instance Pick#(Bit#(8), Bit#(16));
   function pick(x) = {x, ~x};
endinstance

instance Pick#(Bit#(n), Bit#(m)) provisos (Add#(n, n, m));
   function pick(x) = {x, x};
endinstance

instance Pick#(a, a);
   function pick(x) = x;
endinstance

function Bit#(m) doublePick(Bit#(n) x) provisos (Mul#(n, 2, m));
   return pick(x);
endfunction

endpackage
