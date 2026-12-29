package SuperclassNotAClassBSV;

// The superclass proviso names a type, not a typeclass

typeclass Bad#(type a) provisos (Maybe#(a));
   function a useBad(a x);
endtypeclass

endpackage
