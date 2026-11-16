package NoOrphanClassesBSV;

// "no_orphan" alone, and in either order with a coherence annotation

typeclass no_orphan NoOrphanBSV#(type a);
   function Bool noOrphanBSV(a x);
endtypeclass





// An instance in the class's own package is not an orphan
instance NoOrphanBSV#(Bool);
   function noOrphanBSV(x) = x;
endinstance

endpackage
