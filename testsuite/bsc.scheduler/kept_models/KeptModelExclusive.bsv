// 24 rules write one register under pairwise exclusive conditions: no pair of
// rules can fire together.
(* synthesize *)
module mkKeptModelExclusive(Empty);
  Reg#(Bit#(16)) a <- mkRegU;
  Reg#(Bit#(16)) b <- mkRegU;
  Reg#(Bit#(16)) r <- mkRegU;
  Bit#(16) sel = (a + b) ^ (a << 3);
  for (Integer i = 0; i < 24; i = i + 1)
    rule rl;
      if (sel == fromInteger(1000 + i)) r <= fromInteger(i);
    endrule
endmodule
