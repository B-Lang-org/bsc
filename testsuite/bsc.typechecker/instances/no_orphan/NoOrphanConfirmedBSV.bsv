package NoOrphanConfirmedBSV;

import NoOrphanClassesBSV::*;

// Declaring an orphan instance orphan does not allow it when its
// typeclass is not declared orphan (T0127)

instance orphan NoOrphanBSV#(UInt#(n));
   function noOrphanBSV(x) = x == 0;
endinstance

endpackage
