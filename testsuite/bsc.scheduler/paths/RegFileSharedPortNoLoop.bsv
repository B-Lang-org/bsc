// r1 and r2 never fire together and share one read port of the RegFile.
// r3 always fires and reads twice on two more ports, the second read at the
// address returned by the first.  The shared port is not part of that chain,
// so there is no cycle.  This must compile.

import RegFile::*;

(* synthesize *)
module sysRegFileSharedPortNoLoop(Empty);
   RegFile#(Bit#(4), Bit#(4)) rf <- mkRegFileFull;
   Reg#(Bool) c <- mkReg(True);
   Reg#(Bit#(4)) a <- mkReg(0);
   Reg#(Bit#(4)) x <- mkReg(0);
   Reg#(Bit#(4)) y <- mkReg(0);

   rule r1 (c);
      x <= rf.sub(a);
   endrule

   rule r2 (!c);
      x <= rf.sub(a + 1);
   endrule

   rule r3;
      y <= rf.sub(rf.sub(a + 2));
   endrule
endmodule
