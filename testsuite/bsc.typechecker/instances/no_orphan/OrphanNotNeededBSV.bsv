package OrphanNotNeededBSV;

import OrphanClassesBSV::*;
import NoOrphanClassesBSV::*;

// An instance that is not an orphan should not be declared orphan,
// whether or not its typeclass is: each of these gets a warning (T0164)

typedef enum { Local } Local;

instance orphan OrphanBSV#(Local);
   function orphanBSV(x) = True;
endinstance

instance orphan NoOrphanBSV#(Local);
   function noOrphanBSV(x) = True;
endinstance

endpackage
