// The two writes of r are exclusive only when the conditions of both rules
// and of both writes are taken together: x < 4 with y == x, against y > 10.
(* synthesize *)
module mkSchedCondsFourTerms(Empty);
  Reg#(Bit#(8)) x <- mkRegU;
  Reg#(Bit#(8)) y <- mkRegU;
  Reg#(Bit#(8)) r <- mkRegU;
  Reg#(Bit#(8)) s <- mkRegU;
  rule a (x < 4);
    if (y == x) r <= 1;
    s <= 1;
  endrule
  rule b (y > 10);
    if (x != 99) r <= 2;
  endrule
endmodule
