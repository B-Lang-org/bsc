// The method go (enabled only when c) and the rule r (enabled only when !c)
// share one read port of the RegFile.  The value on that port is returned
// by peek, so the argument and the enable of go have a combinational path
// to peek.

import RegFile::*;

interface RegFileSharedPortPathIfc;
   method Action go(Bit#(4) x);
   method Bit#(4) peek;
endinterface

(* synthesize *)
module mkRegFileSharedPortPath(RegFileSharedPortPathIfc);
   RegFile#(Bit#(4), Bit#(4)) rf <- mkRegFileFull;
   Reg#(Bool) c <- mkReg(False);
   Reg#(Bit#(4)) z <- mkReg(0);
   Reg#(Bit#(4)) foo <- mkReg(0);
   Wire#(Bit#(4)) w <- mkDWire(0);

   rule r (!c);
      w <= rf.sub(z);
   endrule

   method Action go(Bit#(4) x) if (c);
      foo <= rf.sub(x);
   endmethod

   method peek = w;
endmodule
