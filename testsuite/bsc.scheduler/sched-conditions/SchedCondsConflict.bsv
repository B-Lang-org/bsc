// Two rules over separate state that can fire together: a real conflict.
(* synthesize *)
module mkSchedCondsConflict(Empty);
  Reg#(Bit#(8)) x <- mkRegU;
  Reg#(Bit#(8)) y <- mkRegU;
  Reg#(Bit#(8)) p <- mkRegU;
  Reg#(Bit#(8)) q <- mkRegU;
  rule one (x > 5);
    p <= q;
  endrule
  rule two (y == 0);
    q <= p;
  endrule
endmodule
