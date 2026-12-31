package NoOrphanMacroBSV;

import NoOrphanClassesBSV::*;

typedef struct { Bool b; } Local deriving (Bits);

// Two instances that come from two uses of one macro have the same
// position.  The first is an orphan and the second is not.
`define INST(ty, body) instance NoOrphanBSV#(ty); function noOrphanBSV(x) = body; endinstance
`INST(Maybe#(Bool), isValid(x)) `INST(Local, x.b)

endpackage
