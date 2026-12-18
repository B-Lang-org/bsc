import Vector::*;

// Two dynamic selections with the same index, into two vectors that are
// built separately but have equal elements.  The elements are not
// constants, so the selections remain in the elaborated module, and they
// are the same expression only when the elements of the two vectors have
// been identified.

function Bit#(8) startVal(Integer k) = fromInteger(10 * k);

function Bit#(8) incr(Reg#(Bit#(8)) r) = r + 1;

(* synthesize *)
module sysDynSelEqualArrays ();
   Vector#(4, Reg#(Bit#(8))) rs <- mapM(mkReg, genWith(startVal));
   Reg#(Bit#(2)) idx <- mkReg(0);
   Reg#(Bool) done <- mkReg(False);

   Vector#(4, Bit#(8)) v1 = map(incr, rs);
   Vector#(4, Bit#(8)) v2 = map(incr, rs);

   // The selections are bound here and are evaluated later, in the rule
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
