// A port of an instantiated module can be named after a class of
// SystemVerilog's built-in std package while a local object has the same
// name.  bsc renames the local object (G0132).  The port name belongs to
// the instantiated module, so the connection keeps it and bsc warns
// about it (G0133).
interface SvStdFormalSub;
   method Action put(Bit#(8) x);
endinterface

import "BVI" ext_sub =
module mkSvStdFormalSub (SvStdFormalSub);
   default_clock clk(CLK);
   default_reset rst(RST_N);
   method put(process) enable(EN_put);
   schedule put C put;
endmodule

(* synthesize *)
module sysSvStdFormal ();
   Reg#(Bit#(8)) process <- mkReg(0);
   SvStdFormalSub s <- mkSvStdFormalSub;
   rule step;
      process <= process + 1;
      s.put(process);
   endrule
endmodule
