package OrphanInstsBSV;

import OrphanClassesBSV::*;

// Each of these is an orphan instance, declared orphan, of a typeclass
// declared orphan, which is allowed

instance orphan OrphanBSV#(UInt#(n));
   function orphanBSV(x) = x == 0;
endinstance





// with provisos
instance orphan OrphanBSV#(Maybe#(a)) provisos (Eq#(a));
   function orphanBSV(x) = True;
endinstance

endpackage
