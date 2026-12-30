import TypeclassHiddenLocal_Leaf::*;

// A typeclass defined here has the same name as an imported typeclass
// whose methods are hidden
typeclass K#(type x);
   function Bool local1(x v);
endtypeclass

instance K#(Bool);
   function Bool local1(Bool v) = v;
endinstance

function Bool fn(Bool v);
   return local1(v) && useK(v);
endfunction
