// Exercises enough of the type machinery that the CType interning
// counters are non-zero, for the -trace-ctype-stats tests below.
// The synonyms give ground types that are not canonical as written,
// so the conversion memo is used as well as the direct path.
typedef Bit#(8) StatByte;
typedef Tuple2#(StatByte, Bool) StatPair;

(* synthesize *)
module mkCTypeStats(Empty);
   Reg#(Bit#(8)) count <- mkReg(0);
   Reg#(StatByte) b1 <- mkRegU;
   Reg#(StatByte) b2 <- mkRegU;
   Reg#(StatPair) p1 <- mkRegU;
   Reg#(StatPair) p2 <- mkRegU;
   rule step;
      count <= count + 1;
      b1 <= b2 + 1;
      p1 <= tuple2(tpl_1(p2), !tpl_2(p2));
   endrule
endmodule
