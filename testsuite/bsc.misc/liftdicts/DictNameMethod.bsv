// A class method with the name that a lifted dictionary would get.
typeclass Foo#(type a);
   function a _lifted_dict0(a x);
endtypeclass

instance Foo#(Bit#(8));
   function Bit#(8) _lifted_dict0(Bit#(8) x) = x + 1;
endinstance

function Bit#(8) useFoo(Bit#(8) x) = _lifted_dict0(x);
