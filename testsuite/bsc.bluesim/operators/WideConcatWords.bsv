// Fields that end on 32-bit word boundaries (a, c, d), followed by a field
// that crosses one (e).
(* synthesize *)
module sysWideConcatWords();
   Reg#(Bit#(32)) a <- mkReg(32'h01234567);
   Reg#(Bit#(16)) b <- mkReg(16'h89ab);
   Reg#(Bit#(16)) c <- mkReg(16'hcdef);
   Reg#(Bit#(32)) d <- mkReg(32'h02468ace);
   Reg#(Bit#(40)) e <- mkReg(40'h13579bdf01);
   Reg#(Bit#(24)) f <- mkReg(24'h234567);
   Reg#(Bit#(160)) w <- mkReg(0);
   Reg#(Bit#(3)) cycle <- mkReg(0);

   rule step;
      w <= {a, b, c, d, e, f};
      a <= a + 32'h11111111;
      b <= b + 1;
      c <= ~c;
      d <= d ^ a;
      e <= e + 40'h0100000001;
      f <= {f[22:0], f[23]};
      cycle <= cycle + 1;
      if (cycle != 0) $display("%h", w);
      if (cycle == 4) $finish(0);
   endrule
endmodule
