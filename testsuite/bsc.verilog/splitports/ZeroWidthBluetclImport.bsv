// Regression test for bluetcl "submodule full": an ActionValue method of an
// import "BVI" module instantiated at zero data width has no result port, so
// its method ports are the enable only.  At a non-zero width the result port
// is listed too.

interface ZeroAVImportIfc#(numeric type n);
   method ActionValue#(Bit#(n)) take();
endinterface

import "BVI" VZeroAVLeaf =
module vMkZeroAVLeaf (ZeroAVImportIfc#(n));
   parameter dw = valueOf(n);
   default_clock clk(CLK);
   default_reset rst(RST_N);
   method DOUT take() enable(EN);
   schedule take C take;
endmodule

(* synthesize *)
module sysZeroWidthBluetclImport();
   ZeroAVImportIfc#(0) z <- vMkZeroAVLeaf;
   ZeroAVImportIfc#(8) p <- vMkZeroAVLeaf;
   Reg#(Bit#(8)) r <- mkReg(0);

   rule go;
      let a <- z.take;
      let b <- p.take;
      r <= b + zeroExtend(a);
   endrule
endmodule
