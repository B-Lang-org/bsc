// 24 rules write one register.  Every condition holds exactly when sel is
// 1000, and each is written in its own way: a witness of one condition is a
// witness of all of them, and every pair of rules can fire together.
(* synthesize *)
module mkKeptModelShared(Empty);
  Reg#(Bit#(16)) a <- mkRegU;
  Reg#(Bit#(16)) b <- mkRegU;
  Reg#(Bit#(16)) r <- mkRegU;
  Bit#(16) sel = (a + b) ^ (a << 3);
  for (Integer i = 0; i < 24; i = i + 1) begin
    Bit#(16) c = fromInteger(i);
    rule rl;
      if ((sel ^ c) == (1000 ^ c)) r <= c;
    endrule
  end
endmodule
