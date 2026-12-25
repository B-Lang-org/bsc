import Vector::*;

// Two dynamic selections with the same index, into two vectors that have
// the same elements but in a different order (elements 1 and 2 are
// swapped).  The two selections are different expressions and must both
// remain in the elaborated module.

function Bit#(8) startVal(Integer k) = fromInteger(10 * k);

function Bit#(8) incr(Reg#(Bit#(8)) r) = r + 1;

function Integer swap12(Integer k) = (k == 1) ? 2 : ((k == 2) ? 1 : k);

(* synthesize *)
module sysDynSelPermutedArrays ();
   Vector#(4, Reg#(Bit#(8))) rs <- mapM(mkReg, genWith(startVal));
   Reg#(Bit#(2)) idx <- mkReg(0);
   Reg#(Bool) done <- mkReg(False);

   function Bit#(8) swapped(Integer k) = incr(rs[swap12(k)]);

   Vector#(4, Bit#(8)) v1 = map(incr, rs);
   Vector#(4, Bit#(8)) v2 = genWith(swapped);

   Bit#(8) x1 = v1[idx];
   Bit#(8) x2 = v2[idx];

   rule step (!done);
      $display("%0d: %0d %0d", idx, x1, x2 + 2);
      for (Integer k = 0; k < 4; k = k + 1)
         rs[k] <= rs[k] + fromInteger(k + 3);
      idx <= idx + 1;
      if (idx == 3 && rs[0] > 20)
         done <= True;
   endrule

   rule finish (done);
      $finish(0);
   endrule
endmodule
