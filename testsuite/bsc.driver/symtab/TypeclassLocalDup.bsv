import TypeclassDupSuperAbstract_Wrapper::*;
import TypeclassDupSuperAbstract_Leaf::*;

// The imported class C is seen both with and without its methods,
// and it has more fields than this local class.
typeclass C#(type x);
   function Bool local1(x v);
endtypeclass

instance C#(Bool);
   function Bool local1(Bool v) = v;
endinstance

function Bool fn(Bool x) = local1(x);
