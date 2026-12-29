// Regression test verifying that Bit#(0) method results and arguments carry
// their implicit conditions across synthesis boundaries (both RDY_first on a
// synthesized FIFO#(Bit#(0)) and an argument-derived guard from zf.first).

import FIFO::*;

(* synthesize *)
module mkZeroFifo(FIFO#(Bit#(0)));
   FIFO#(Bit#(0)) f <- mkFIFO;
   return f;
endmodule

interface ZeroImpCondLeaf;
   method Action putZ(Bit#(0) z);
   method Bit#(8) cnt;
endinterface

(* synthesize *)
module mkZeroImpCondLeaf(ZeroImpCondLeaf);
   Reg#(Bit#(8)) c <- mkReg(0);

   method Action putZ(Bit#(0) z);
      c <= c + 1;
   endmethod

   method cnt = c;
endmodule

(* synthesize *)
module sysZeroWidthImpCond();
   FIFO#(Bit#(0)) f  <- mkZeroFifo;
   FIFO#(Bit#(0)) zf <- mkFIFO;
   ZeroImpCondLeaf leaf <- mkZeroImpCondLeaf;
   Reg#(Bit#(4)) n <- mkReg(0);

   rule peek;
      $display("ERROR: peek fired (%b)", f.first);
   endrule

   rule argGuard;
      leaf.putZ(zf.first);
   endrule

   rule fin;
      n <= n + 1;
      if (n == 5) begin
         $display("cnt=%0d", leaf.cnt);
         $finish(0);
      end
   endrule
endmodule
