package SuperclassCycle;
typeclass CA#(type t) provisos (CB#(t));
   function t fa(t x);
endtypeclass
typeclass CB#(type t) provisos (CA#(t));
   function t fb(t x);
endtypeclass
function t useA(t x) provisos (CA#(t)) = fa(x);
endpackage
