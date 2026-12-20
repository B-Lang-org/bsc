// Regression test verifying that folding a concrete Bit#(0) value-method read
// to 0 in IExpand removes the method use uniformly (so a BVI `peek C poke`
// schedule conflict no longer blocks a rule that only reads a 0-bit value).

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

(* synthesize *)
module sysZeroWidthSchedFold();
   ZeroSchedIfc#(Bit#(0)) leaf <- vMkZeroSchedLeaf;
   Reg#(Bit#(8)) a <- mkReg(0);
   Reg#(Bit#(4)) cyc <- mkReg(0);

   rule ra;
      $display("v=%0d a=%0d", leaf.peek, a);
      a <= a + 1;
   endrule

   (* descending_urgency = "rb, ra" *)
   rule rb;
      leaf.poke;
   endrule

   rule stop;
      cyc <= cyc + 1;
      if (cyc == 5) begin
         $display("final a=%0d", a);
         $finish(0);
      end
   endrule
endmodule
