package QualifiedSuperclassDefs;

typeclass Parent#(type a);
   function Integer pval(a x);
endtypeclass

instance Parent#(Bool);
   function Integer pval(Bool x) = 100;
endinstance

endpackage
