export K;
export useK;

// A typeclass that is exported without its methods
typeclass K#(type x);
   function Bool k1(x v);
   function Bool k2(x v);
endtypeclass

instance K#(Bool);
   function Bool k1(Bool v) = v;
   function Bool k2(Bool v) = !v;
endinstance

function Bool useK(x v) provisos (K#(x));
   return k1(v) && k2(v);
endfunction
