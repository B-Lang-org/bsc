// Regression test verifying that a zero-width value method of an import "BVI"
// module is still a use of that method: the schedule annotations of the
// import apply to the caller and the argument port of the method is driven.

interface ZeroSchedIfc#(type d);
   method d peek();
   method Action poke();
endinterface

import "BVI" VZeroSchedLeaf =
module vMkZeroSchedLeaf (ZeroSchedIfc#(d)) provisos (Bits#(d, sd));
   parameter dw = valueOf(sd);
   default_clock clk(CLK);
   default_reset rst(RST_N);
   method DOUT peek();
   method poke() enable(EN);
   schedule peek CF peek;
   schedule peek C poke;
   schedule poke C poke;
endmodule

// peek C poke: rb fires in the even cycles and blocks ra there
(* synthesize *)
module sysZeroWidthImportSched();
   ZeroSchedIfc#(Bit#(0)) leaf <- vMkZeroSchedLeaf;
   Reg#(Bit#(8)) a <- mkReg(0);
   Reg#(Bit#(4)) cyc <- mkReg(0);

   rule ra;
      $display("v=%0d a=%0d", leaf.peek, a);
      a <= a + 1;
   endrule

   (* descending_urgency = "rb, ra" *)
   rule rb (cyc[0] == 0);
      leaf.poke;
   endrule

   rule stop;
      cyc <= cyc + 1;
      if (cyc == 6) begin
         $display("final a=%0d", a);
         $finish(0);
      end
   endrule
endmodule

interface ZeroFifoIfc#(type d);
   method d first();
   method Action deq();
endinterface

import "BVI" VZeroSchedFifo =
module vMkZeroSchedFifo (ZeroFifoIfc#(d)) provisos (Bits#(d, sd));
   parameter dw = valueOf(sd);
   default_clock clk(CLK);
   default_reset rst(RST_N);
   method DOUT first() ready(EMPTY_N);
   method deq() enable(DEQ) ready(RDY_DEQ);
   schedule first CF first;
   schedule first SB deq;
   schedule deq C deq;
endmodule

// first SB deq, where first has a ready signal: r1 must come before r2,
// but r2 reads the register that r1 writes, so r1 blocks r2
(* synthesize *)
module sysZeroWidthImportFifo();
   ZeroFifoIfc#(Bit#(0)) f <- vMkZeroSchedFifo;
   Reg#(Bit#(8)) x <- mkReg(8'h40);
   Reg#(Bit#(8)) y <- mkReg(0);

   rule r1;
      Bit#(0) v = f.first;
      x <= x + 1;
      $display("r1 v=%0d", v);
   endrule

   rule r2;
      f.deq;
      y <= x;
   endrule
endmodule

interface ZeroLookupIfc#(type d);
   method d lookup(Bit#(4) addr);
endinterface

import "BVI" VZeroSchedLookup =
module vMkZeroSchedLookup (ZeroLookupIfc#(d)) provisos (Bits#(d, sd));
   parameter dw = valueOf(sd);
   default_clock clk(CLK);
   default_reset rst(RST_N);
   method DOUT lookup(ADDR);
   schedule lookup C lookup;
endmodule

// the argument port of lookup is driven by the call
(* synthesize *)
module sysZeroWidthImportLookup();
   ZeroLookupIfc#(Bit#(0)) m <- vMkZeroSchedLookup;
   Reg#(Bit#(4)) a <- mkReg(3);

   rule r1;
      $display("r1 %0d", m.lookup(a));
   endrule
endmodule
