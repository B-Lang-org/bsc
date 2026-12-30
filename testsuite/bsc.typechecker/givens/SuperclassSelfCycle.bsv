package SuperclassSelfCycle;
typeclass CS#(type t) provisos (CS#(t));
   function t fs(t x);
endtypeclass
function t useS(t x) provisos (CS#(t)) = fs(x);
endpackage
