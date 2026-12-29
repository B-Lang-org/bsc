// RegFile.sub is combinational from ADDR to D_OUT.  Verify that bsc records
// the combinational paths for direct reads, chained reads across distinct
// read ports (without reporting a false cycle), and mkRegFileWCF.

import RegFile::*;

interface RegFileCombPathIfc;
   method Bit#(8) lookup(Bit#(4) addr);
   method Bit#(8) lookup2(Bit#(4) addr);
   method Bit#(8) wcfLookup(Bit#(4) addr);
   method Action write(Bit#(4) addr, Bit#(8) val);
   method Action wcfWrite(Bit#(4) addr, Bit#(8) val);
endinterface

(* synthesize *)
module mkRegFileCombPath(RegFileCombPathIfc);
   RegFile#(Bit#(4), Bit#(8)) rf <- mkRegFileFull;
   RegFile#(Bit#(4), Bit#(8)) rfwcf <- mkRegFileWCF(0, 15);

   method Bit#(8) lookup(Bit#(4) addr) = rf.sub(addr);
   method Bit#(8) lookup2(Bit#(4) addr) = rf.sub(rf.sub(addr)[3:0]);
   method Bit#(8) wcfLookup(Bit#(4) addr) = rfwcf.sub(addr);
   method Action write(Bit#(4) addr, Bit#(8) val) = rf.upd(addr, val);
   method Action wcfWrite(Bit#(4) addr, Bit#(8) val) = rfwcf.upd(addr, val);
endmodule
