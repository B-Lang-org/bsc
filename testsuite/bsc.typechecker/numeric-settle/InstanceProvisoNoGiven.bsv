package InstanceProvisoNoGiven;

// As InstanceProvisoWithGiven, without a same-class given in scope.

typeclass Scale#(type a, type b);
   function Bit#(8) scale(a x, b y);
endtypeclass

instance Scale#(Bit#(n), Bit#(m)) provisos (Add#(n, n, m));
   function scale(x, y) = 0;
endinstance

function Bit#(8) useScale(Bit#(n) x, Bit#(m) y) provisos (Mul#(n, 2, m));
   return scale(x, y);
endfunction

endpackage
