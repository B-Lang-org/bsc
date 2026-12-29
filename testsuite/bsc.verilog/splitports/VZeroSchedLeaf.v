module VZeroSchedLeaf(CLK, RST_N, DOUT, EN);
   parameter dw = 0;
   input CLK;
   input RST_N;
   input EN;
   output [((dw > 0) ? dw - 1 : 0) : 0] DOUT;
   assign DOUT = 0;
endmodule
