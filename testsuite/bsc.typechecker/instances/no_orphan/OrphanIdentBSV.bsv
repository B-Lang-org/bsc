package OrphanIdentBSV;

// "orphan" is a keyword only right after "typeclass" and "instance".
// Everywhere else it is an ordinary identifier.

typedef struct { Bool orphan; } OrphanField deriving (Bits, Eq);

interface OrphanIfc;
   method Bool orphan();
endinterface

function Bool useOrphan(OrphanField orphan);
   return !orphan.orphan;
endfunction

typeclass OrphanMethodBSV#(type a);
   function Bool orphanOf(a orphan);
endtypeclass

instance OrphanMethodBSV#(OrphanField);
   function orphanOf(orphan) = orphan.orphan;
endinstance

endpackage
