import Vector::*;

// Six conditions written in three ways two by two: a && b and b && a,
// x == y and y == x, x != y and !(y == x).  The two of a kind are different
// expressions that convert to one solver term.  The batch counts conditions
// as expressions: six of them, and seven pairs among the rules that share a
// variable.
(* synthesize *)
module mkBatchSameTerms(Empty);
   Reg#(Bool) a <- mkReg(False);
   Reg#(Bool) b <- mkReg(False);
   Reg#(UInt#(8)) x <- mkReg(0);
   Reg#(UInt#(8)) y <- mkReg(0);
   Vector#(6, Reg#(UInt#(16))) rs <- replicateM(mkReg(0));
   rule r0 (a && b);
      rs[0] <= 1;
   endrule
   rule r1 (b && a);
      rs[1] <= 1;
   endrule
   rule r2 (x == y);
      rs[2] <= 1;
   endrule
   rule r3 (y == x);
      rs[3] <= 1;
   endrule
   rule r4 (x != y);
      rs[4] <= 1;
   endrule
   rule r5 (!(y == x));
      rs[5] <= 1;
   endrule
endmodule
