// Rule "free" has no condition and writes r under the condition of rule g2,
// which is exclusive with the condition of rule g1.
(* synthesize *)
module mkSchedCondsMixed(Empty);
  Reg#(Bit#(8)) x <- mkRegU;
  Reg#(Bit#(8)) r <- mkRegU;
  Reg#(Bit#(8)) s <- mkRegU;
  rule g1 (x < 3);
    r <= 1;
  endrule
  rule g2 (x > 5);
    s <= 2;
  endrule
  rule free;
    if (x > 5) r <= 3;
  endrule
endmodule
