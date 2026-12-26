package OrphanInstsUnconfirmedBSV;

import OrphanClassesBSV::*;

// An orphan instance of a typeclass declared orphan must be declared
// orphan too ("instance orphan"); this one is not (T0127)

instance OrphanBSV#(UInt#(n));
   function orphanBSV(x) = x == 0;
endinstance

endpackage
