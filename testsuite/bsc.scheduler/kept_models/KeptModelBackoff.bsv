// 64 rules write one register, each under a condition over a register of its
// own: every pair can fire together, and one witness can satisfy all the
// conditions at once.
(* synthesize *)
module mkKeptModelBackoff(Empty);
  Reg#(Bit#(16)) a <- mkRegU;
  Reg#(Bit#(16)) b <- mkRegU;
  Reg#(Bit#(16)) r <- mkRegU;
  Bit#(16) sel = (a + b) ^ (a << 3);
  for (Integer i = 0; i < 64; i = i + 1) begin
    Reg#(Bit#(16)) k <- mkRegU;
    rule rl;
      if (sel + k == fromInteger(1000 + i)) r <= fromInteger(i);
    endrule
  end
endmodule
