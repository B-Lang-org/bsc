// Two rules that never fire together share one read port of the RegFile.
// The value read by r1 is the address of the read in r2 (through a wire),
// so the shared port has a combinational path from D_OUT back to ADDR.
// This must be rejected with G0148.

import RegFile::*;

(* synthesize *)
module sysRegFileSharedPortLoop(Empty);
   RegFile#(Bit#(4), Bit#(4)) rf <- mkRegFileFull;
   RWire#(Bit#(4)) rw <- mkRWire;
   Reg#(Bool) c <- mkReg(True);
   Reg#(Bit#(4)) a <- mkReg(0);
   Reg#(Bit#(4)) foo <- mkReg(0);

   rule r1 (c);
      rw.wset(rf.sub(a));
   endrule

   rule r2 (!c);
      if (rw.wget matches tagged Valid .v)
         foo <= rf.sub(v);
   endrule
endmodule
