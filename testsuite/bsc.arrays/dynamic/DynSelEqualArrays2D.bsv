import Vector::*;

// Two dynamic selections with the same two indices, into two nested
// vectors that are built separately but have equal elements.  The
// selections of the inner level are the elements of the arrays of the
// outer level, so the outer selections are the same expression only when
// the inner selections have been identified.

function Bit#(8) startVal(Integer k) = fromInteger(10 * k);

function Bit#(8) incr(Reg#(Bit#(8)) r) = r + 1;

(* synthesize *)
module sysDynSelEqualArrays2D ();
   Vector#(4, Reg#(Bit#(8))) rs <- mapM(mkReg, genWith(startVal));
   Reg#(Bit#(1)) i <- mkReg(0);
   Reg#(Bit#(1)) j <- mkReg(0);
   Reg#(Bool) done <- mkReg(False);

   function Vector#(2, Bit#(8)) row(Integer r) =
      cons(incr(rs[2 * r]), cons(incr(rs[2 * r + 1]), nil));

   Vector#(2, Vector#(2, Bit#(8))) m1 = genWith(row);
   Vector#(2, Vector#(2, Bit#(8))) m2 = genWith(row);

   Bit#(8) x1 = m1[i][j];
   Bit#(8) x2 = m2[i][j];

   rule step (!done);
      $display("%0d %0d: %0d %0d", i, j, x1, x2 + 2);
      for (Integer k = 0; k < 4; k = k + 1)
         rs[k] <= rs[k] + fromInteger(k + 3);
      j <= j + 1;
      if (j == 1)
         i <= i + 1;
      if (i == 1 && j == 1 && rs[0] > 20)
         done <= True;
   endrule

   rule finish (done);
      $finish(0);
   endrule
endmodule
