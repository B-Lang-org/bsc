// The RegFile constructors that load their contents from a file use their
// own Verilog imports.  Check that these also record the ADDR -> D_OUT path.

import RegFile::*;

interface RegFileLoadCombPathIfc;
   method Bit#(8) loadLookup(Bit#(4) addr);
   method Bit#(8) wcfLoadLookup(Bit#(4) addr);
endinterface

(* synthesize *)
module mkRegFileLoadCombPath(RegFileLoadCombPathIfc);
   RegFile#(Bit#(4), Bit#(8)) rf <- mkRegFileLoad("mem.hex", 0, 15);
   RegFile#(Bit#(4), Bit#(8)) rfwcf <- mkRegFileWCFLoad("mem.hex", 0, 15);

   method Bit#(8) loadLookup(Bit#(4) addr) = rf.sub(addr);
   method Bit#(8) wcfLoadLookup(Bit#(4) addr) = rfwcf.sub(addr);
endmodule
