// The condition of r1 reads the RegFile at an address that comes from a wire
// written by r2.  r1 is more urgent than r2 and the two rules conflict, so
// the WILL_FIRE of r2 depends on the CAN_FIRE of r1, which depends through the
// RegFile read on the WILL_FIRE of r2.  This must be rejected with G0030.

import RegFile::*;

(* synthesize *)
module sysRegFileUrgencyLoop(Empty);
   RegFile#(Bit#(4), Bit#(4)) rf <- mkRegFileFull;
   Wire#(Bit#(4)) w <- mkDWire(0);
   Reg#(Bit#(8)) c <- mkReg(0);

   (* descending_urgency = "r1, r2" *)
   rule r1 (rf.sub(w) == 0);
      c <= c + 1;
   endrule

   rule r2;
      w <= 3;
      c <= c + 2;
   endrule
endmodule
