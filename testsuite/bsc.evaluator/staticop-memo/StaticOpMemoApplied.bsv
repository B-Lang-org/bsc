import Vector::*;
import Array::*;

// An element of an if-DAG of arrays of functions is selected with a
// constant index and applied.  The arrays have different lengths, so the
// conditional is not merged into the elements, and the leaf arrays are
// reached along several paths.

(* synthesize *)
module sysStaticOpMemoApplied(Empty);
   Vector#(3, Reg#(Bool)) c <- replicateM(mkReg(False));
   Vector#(3, Reg#(Bool)) d <- replicateM(mkReg(False));
   Reg#(UInt#(3)) n <- mkReg(0);
   Reg#(Bit#(8)) r1 <- mkReg(1);

   function Bit#(8) addR1(Bit#(8) x) = x + r1;

   Vector#(2, function Bit#(8) f(Bit#(8) x)) vecA = replicate(addR1);
   Vector#(3, function Bit#(8) f(Bit#(8) x)) vecB = replicate(addR1);
   Array#(function Bit#(8) f(Bit#(8) x)) arrB = vectorToArray(vecB);
   Array#(function Bit#(8) f(Bit#(8) x)) x = vectorToArray(vecA);
   for (Integer i = 0; i < 3; i = i + 1)
      x = c[i] ? x : (d[i] ? x : arrB);

   rule step;
      Bit#(8) o = x[0](10);
      $display("n=%0d o=%0d", n, o);
      r1 <= r1 + 5;
      c[0] <= !c[0];
      d[1] <= !d[1];
      if (n == 3) $finish(0); else n <= n + 1;
   endrule
endmodule
