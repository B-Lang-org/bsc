package ClassExportNoDotsInst;

// Test that an instance cannot be declared for a typeclass imported
// without (..), because its methods are hidden.

import ClassExportNoDotsLib::*;

// not even an empty instance
instance Shape#(Box);
endinstance

instance Shape#(Bit#(8));
   function Bool isRound(Bit#(8) x) = True;
   function Bit#(8) scale(Bit#(8) x) = x;
endinstance

endpackage
