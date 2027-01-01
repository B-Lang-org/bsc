// An instance that fixes the dependent type of its class, where a proviso
// of the function can fix it differently.
typeclass D#(type a);
   function Bit#(8) dval(a x);
endtypeclass

typeclass C#(type a, type b) dependencies (a determines b);
   function Bit#(8) getC(a x);
   function b valC(a x);
endtypeclass

instance C#(x, UInt#(8)) provisos (D#(x));
   function Bit#(8) getC(x a) = dval(a);
   function UInt#(8) valC(x a) = unpack(dval(a));
endinstance

// The type of the element is known only after the arguments are checked.
typeclass E#(type a, type b) dependencies (a determines b);
   function b getE(a x);
endtypeclass

instance E#(Maybe#(a), a);
   function a getE(Maybe#(a) m) = fromMaybe(?, m);
endinstance

function t2 apply1(function t2 k(t1 x), t1 y) = k(y);
function t2 apply2(t1 y, function t2 k(t1 x)) = k(y);

// The instance must not be chosen: the proviso says how to get C#(a, ..).
function Bit#(8) f1(Maybe#(a) m) provisos (C#(a, Int#(8)), D#(a)) =
   apply1(getC, getE(m));
function Bit#(8) f2(Maybe#(a) m) provisos (C#(a, Int#(8)), D#(a)) =
   apply2(getE(m), getC);

// Without D#(a) the instance cannot be used at all.
function Int#(8) g1(Maybe#(a) m) provisos (C#(a, Int#(8))) =
   apply1(valC, getE(m));
function Int#(8) g2(Maybe#(a) m) provisos (C#(a, Int#(8))) =
   apply2(getE(m), valC);
