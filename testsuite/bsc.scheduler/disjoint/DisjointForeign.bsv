// Two rules write one register, under a foreign predicate and its negation.
// The rules can never fire together.
import "BDPI" function Bool ext_pred(Bit#(8) x);

(* synthesize *)
module mkDisjointForeign(Empty);
  Reg#(Bit#(8)) x <- mkRegU;
  Reg#(Bit#(8)) r <- mkRegU;
  rule yes (ext_pred(x));
    r <= 1;
  endrule
  rule no (!ext_pred(x));
    r <= 2;
  endrule
endmodule
