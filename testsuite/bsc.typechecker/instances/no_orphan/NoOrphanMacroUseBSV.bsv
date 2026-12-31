package NoOrphanMacroUseBSV;

import NoOrphanClassesBSV::*;
import NoOrphanMacroBSV::*;

// The instance for Local has no error, so this module can be generated
(* synthesize *)
module mkNoOrphanMacroUseBSV(Empty);
   Reg#(Bool) r <- mkReg(False);
   rule step;
      Local l = Local { b: r };
      r <= noOrphanBSV(l);
   endrule
endmodule

endpackage
