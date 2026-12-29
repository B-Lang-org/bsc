// Feeding a RegFile read back into itself through a combinational Wire
// forms a real combinational cycle and must be rejected with G0032.

import RegFile::*;

(* synthesize *)
module sysRegFileCombCycle(Empty);
   RegFile#(Bit#(4), Bit#(4)) rf <- mkRegFileFull;
   Wire#(Bit#(4)) w <- mkDWire(0);

   rule loop;
      w <= rf.sub(w);
   endrule
endmodule
