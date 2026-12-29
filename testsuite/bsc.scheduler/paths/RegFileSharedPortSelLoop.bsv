// r2 and r3 never fire together and share one read port of the RegFile; the
// WILL_FIRE of each selects its address.  The condition of r0 reads the value
// that r3 reads on the port (through a wire), and r0 is more urgent than r2,
// which it conflicts with.  The WILL_FIRE of r2 then depends on itself
// through the shared port (the default optimizations remove that selector
// again; -no-opt-ATS keeps it).  This must be rejected with G0148.

import RegFile::*;

(* synthesize *)
module sysRegFileSharedPortSelLoop(Empty);
   RegFile#(Bit#(4), Bit#(4)) rf <- mkRegFileFull;
   Wire#(Bit#(4)) w <- mkDWire(0);
   Reg#(Bool) c <- mkReg(False);
   Reg#(Bit#(4)) a <- mkReg(0);
   Reg#(Bit#(4)) b <- mkReg(1);
   Reg#(Bit#(4)) x <- mkReg(0);

   (* descending_urgency = "r0, r2" *)
   rule r0 (w == 5);
      x <= x + 1;
   endrule

   rule r2 (c);
      x <= x + rf.sub(a);
   endrule

   rule r3 (!c);
      w <= rf.sub(b);
   endrule
endmodule
