// As DisjointForeign, with a foreign predicate that takes no argument.
import "BDPI" function Bool ext_flag();

(* synthesize *)
module mkDisjointForeignNoArg(Empty);
  Reg#(Bit#(8)) r <- mkRegU;
  rule yes (ext_flag());
    r <= 1;
  endrule
  rule no (!ext_flag());
    r <= 2;
  endrule
endmodule
