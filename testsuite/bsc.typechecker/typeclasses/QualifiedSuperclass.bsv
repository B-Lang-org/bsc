package QualifiedSuperclass;

import QualifiedSuperclassDefs::*;

// The superclass is written with its package qualifier
typeclass Child#(type a) provisos (QualifiedSuperclassDefs::Parent#(a));
   function Integer cval(a x);
endtypeclass

instance Child#(Bool);
   function Integer cval(Bool x) = 3;
endinstance

instance Parent#(UInt#(4));
   function Integer pval(UInt#(4) x) = 7;
endinstance

instance Child#(UInt#(4));
   function Integer cval(UInt#(4) x) = 20;
endinstance

// Reaches the superclass through the subclass proviso
function Integer both(a x) provisos (Child#(a));
   return pval(x) + cval(x);
endfunction

(* synthesize *)
module mkQualifiedSuperclass(Empty);
   UInt#(4) u = 1;
   rule r;
      $display("%0d %0d", both(True), both(u));
      $finish;
   endrule
endmodule

endpackage
