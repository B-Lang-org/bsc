// Two rules under a foreign predicate and its negation.
import "BDPI" function Bool ext_pred(Bit#(8) x);
(* synthesize *)
module mkSchedCondsForeign(Empty);
  Reg#(Bit#(8)) x <- mkRegU;
  Reg#(Bit#(8)) p <- mkRegU;
  Reg#(Bit#(8)) q <- mkRegU;
  rule yes (ext_pred(x));
    p <= q;
  endrule
  rule no (!ext_pred(x));
    q <= p;
  endrule
endmodule
