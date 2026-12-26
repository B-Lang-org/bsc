package NoOrphanClassesBSV;

// Typeclasses not declared "orphan"

typeclass NoOrphanBSV#(type a);
   function Bool noOrphanBSV(a x);
endtypeclass



// An instance in the class's own package is not an orphan
instance NoOrphanBSV#(Bool);
   function noOrphanBSV(x) = x;
endinstance

endpackage
