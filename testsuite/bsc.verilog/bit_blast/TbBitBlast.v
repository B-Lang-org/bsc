// Drive the bit-blasted wrapper of mkBitBlast one bit at a time.
module TbBitBlast(CLK, RST_N);
   input CLK;
   input RST_N;

   reg [3:0] cycle;
   initial cycle = 0;

   wire [3:0] x = cycle + 4'd6;
   wire       flag_in = cycle[0];
   wire       en = cycle >= 2 && cycle < 6;
   wire [3:0] get;
   wire       flag_out, rdy_put, rdy_get, rdy_flag;

   mkBitBlastBB dut(.CLK(CLK), .RST_N(RST_N),
                    .PUT_X_0(x[0]), .PUT_X_1(x[1]), .PUT_X_2(x[2]), .PUT_X_3(x[3]),
                    .PUT_FLAG(flag_in), .EN_PUT(en), .RDY_PUT(rdy_put),
                    .GET_0(get[0]), .GET_1(get[1]), .GET_2(get[2]), .GET_3(get[3]),
                    .RDY_GET(rdy_get), .FLAG(flag_out), .RDY_FLAG(rdy_flag));

   always @(posedge CLK) begin
      if (RST_N != `BSV_RESET_VALUE) begin
         $display("cycle %0d: put %0d %0d en %0d, get %0d flag %0d, ready %0d%0d%0d",
                  cycle, x, flag_in, en, get, flag_out, rdy_put, rdy_get, rdy_flag);
         cycle <= cycle + 1;
         if (cycle == 7) $finish(0);
      end
   end
endmodule
