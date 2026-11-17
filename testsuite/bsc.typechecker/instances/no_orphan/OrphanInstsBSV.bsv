package OrphanInstsBSV;

import OrphanClassesBSV::*;

// Each of these is an orphan instance of a typeclass declared orphan,
// which is allowed with a warning (T0127)

instance OrphanBSV#(UInt#(n));
   function orphanBSV(x) = x == 0;
endinstance





endpackage
