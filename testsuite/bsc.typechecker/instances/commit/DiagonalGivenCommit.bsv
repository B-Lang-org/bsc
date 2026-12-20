// The given CC#(4, 8, 12) can never equal CC#(r, r, m): it must not keep
// the match of the instance from being committed.  The proviso of the
// instance is then proved from the function's own proviso.
typeclass CC#(numeric type a, numeric type b, numeric type m);
   function Bit#(m) ccv(Bit#(a) x, Bit#(b) y);
endtypeclass

instance CC#(w, w, m) provisos (Add#(w, w, m));
   function ccv(x, y) = {x, y};
endinstance

function Bit#(m) f(Bit#(r) x) provisos (CC#(4, 8, 12), Mul#(r, 2, m));
   return ccv(x, x);
endfunction
