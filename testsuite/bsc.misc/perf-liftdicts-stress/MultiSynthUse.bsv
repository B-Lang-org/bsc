package MultiSynthUse;

// A consumer of MultiSynth that imports neither DA nor DB.  The
// definitions it loads from MultiSynth refer to DA's dictionaries,
// because the fixup of MultiSynth dropped its own equal ones.

import TBase::*;
import MultiSynth::*;

(* synthesize *)
module sysMultiSynthUse(Empty);
   Probe a <- mkProbeA;
   Probe c <- mkProbeC;
   rule r;
      Box#(Box#(Y0)) bv = Box { g: Box { g: Y0 { f: 8'd7 } } };
      Box#(Box#(Box#(Y0))) dv = Box { g: Box { g: Box { g: Y0 { f: 8'd9 } } } };
      $display("a=%0d c=%0d f=%0d d=%0d", a.val, c.val, localForce(bv), localDeep(dv));
      $finish(0);
   endrule
endmodule

endpackage
