// The condition of rule "never" cannot hold.  It reads no state that the
// condition of rule "other" reads.
(* synthesize *)
module mkSchedCondsUnsatRule(Empty);
  Reg#(Bit#(8)) x <- mkRegU;
  Reg#(Bit#(8)) y <- mkRegU;
  Reg#(Bit#(8)) p <- mkRegU;
  Reg#(Bit#(8)) q <- mkRegU;
  rule never (x > 5 && x < 3);
    p <= q;
  endrule
  rule other (y == 0);
    q <= p;
  endrule
endmodule
