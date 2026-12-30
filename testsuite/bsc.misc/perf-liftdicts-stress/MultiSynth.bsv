package MultiSynth;

// One redirect map for a whole compile (FixupDefs).
//
// DA and DB lift the same 400 dictionaries, so in a package that
// imports both, DB's are redirected to DA's: in the fixup of the
// package and again in the fixup that follows each synthesized module.
// localForce adds two dictionaries of this package's own, which the
// first fixup drops in favour of DA's.  localDeep adds a third, which
// stays; its definition refers to one of the dropped two.

import TBase::*;
import DA::*;
import DB::*;

function Bit#(8) localForce(Box#(Box#(Y0)) x) = getC(x);
function Bit#(8) localDeep(Box#(Box#(Box#(Y0))) x) = getC(x);

interface Probe;
   method Bit#(8) val;
endinterface

(* synthesize *)
module mkProbeA(Probe);
   Box#(Box#(Y0)) bv = Box { g: Box { g: Y0 { f: 8'd30 } } };
   method val = da0(bv) + db0(bv) + localForce(bv);
endmodule

(* synthesize *)
module mkProbeB(Probe);
   Box#(Box#(Y1)) bv = Box { g: Box { g: Y1 { f: 8'd31 } } };
   method val = da1(bv) + db1(bv);
endmodule

(* synthesize *)
module mkProbeC(Probe);
   Box#(Box#(Y2)) bv = Box { g: Box { g: Y2 { f: 8'd32 } } };
   Box#(Box#(Box#(Y0))) dv = Box { g: Box { g: Box { g: Y0 { f: 8'd5 } } } };
   method val = da2(bv) + db2(bv) + localDeep(dv);
endmodule

(* synthesize *)
module sysMultiSynth(Empty);
   Probe a <- mkProbeA;
   Probe b <- mkProbeB;
   Probe c <- mkProbeC;
   rule r;
      $display("a=%0d b=%0d c=%0d", a.val, b.val, c.val);
      $finish(0);
   endrule
endmodule

endpackage
