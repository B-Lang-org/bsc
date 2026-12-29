// Two rules that fire in the same cycle each get their own read port, so the
// value read by r1 may be the address of the read in r2.  This must compile.

import RegFile::*;

(* synthesize *)
module sysRegFileTwoPortChain(Empty);
   RegFile#(Bit#(4), Bit#(4)) rf <- mkRegFileFull;
   RWire#(Bit#(4)) rw <- mkRWire;
   Reg#(Bit#(4)) a <- mkReg(0);
   Reg#(Bit#(4)) foo <- mkReg(0);

   rule r1;
      rw.wset(rf.sub(a));
   endrule

   rule r2;
      if (rw.wget matches tagged Valid .v)
         foo <= rf.sub(v);
   endrule
endmodule
