package OverlapBoundVars;

// Whether the first instance applies depends on how the caller of "f"
// instantiates t1 and t2, so the second instance may not be selected
// inside "f".  The legacy flag does not change this.

typeclass C#(type a, type b);
  function Bit#(8) c(a x, b y);
endtypeclass

instance C#(a, a);
  function c(x, y) = 1;
endinstance

instance C#(a, b);
  function c(x, y) = 2;
endinstance

function Bit#(8) f(t1 x, t2 y) = c(x, y);

endpackage
