// Two rules write one register, under a foreign predicate of one value and
// its negation for another value.  The rules can fire together.
import "BDPI" function Bool ext_pred(Bit#(8) x);

(* synthesize *)
module mkDisjointForeignArgs(Empty);
  Reg#(Bit#(8)) x <- mkRegU;
  Reg#(Bit#(8)) y <- mkRegU;
  Reg#(Bit#(8)) r <- mkRegU;
  rule yes (ext_pred(x));
    r <= 1;
  endrule
  rule no (!ext_pred(y));
    r <= 2;
  endrule
endmodule
