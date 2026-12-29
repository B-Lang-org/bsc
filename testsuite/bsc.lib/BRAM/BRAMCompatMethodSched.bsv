// The schedule dump of each module lists the relation of every pair of
// methods, so comparing the six dumps covers the schedule of each BVI import
// in BRAM_Compat.bsv, the three that load a file included.  The modules are
// only compiled, so that file is never read.

import BRAM_Compat::*;

(* synthesize, always_ready *)
module sysCompatBRAM1(BRAM_PORT#(Bit#(4), Bit#(8)));
   BRAM_PORT#(Bit#(4), Bit#(8)) b <- vBRAM1(False);
   return b;
endmodule

(* synthesize, always_ready *)
module sysCompatBRAM1Load(BRAM_PORT#(Bit#(4), Bit#(8)));
   BRAM_PORT#(Bit#(4), Bit#(8)) b <- vBRAM1Load(False, "bram.txt", 0);
   return b;
endmodule

(* synthesize, always_ready *)
module sysCompatBRAM1BE(BRAM_PORT_BE#(Bit#(4), Bit#(16), 2));
   BRAM_PORT_BE#(Bit#(4), Bit#(16), 2) b <- vBRAM1BE(False);
   return b;
endmodule

(* synthesize, always_ready *)
module sysCompatBRAM1BELoad(BRAM_PORT_BE#(Bit#(4), Bit#(16), 2));
   BRAM_PORT_BE#(Bit#(4), Bit#(16), 2) b <- vBRAM1BELoad(False, "bram.txt", 0);
   return b;
endmodule

(* synthesize, always_ready *)
module sysCompatBRAM2(BRAM_DUAL_PORT#(Bit#(4), Bit#(8)));
   Clock clk <- exposeCurrentClock;
   Reset rst <- exposeCurrentReset;
   BRAM_DUAL_PORT#(Bit#(4), Bit#(8)) b <- vBRAM2(False, clk, rst, clk, rst);
   return b;
endmodule

(* synthesize, always_ready *)
module sysCompatBRAM2Load(BRAM_DUAL_PORT#(Bit#(4), Bit#(8)));
   Clock clk <- exposeCurrentClock;
   Reset rst <- exposeCurrentReset;
   BRAM_DUAL_PORT#(Bit#(4), Bit#(8)) b <- vBRAM2Load(False, clk, rst, clk, rst,
                                                     "bram.txt", 0);
   return b;
endmodule
