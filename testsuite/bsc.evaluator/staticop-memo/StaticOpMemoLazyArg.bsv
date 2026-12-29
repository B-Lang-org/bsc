import Vector::*;

// A function field is selected through an if-DAG whose leaves are dynamic
// selections, and applied.  The result of a leaf reached along two paths
// is a constructor whose argument (a concatenation) has not been
// evaluated yet when the result is shared.

typedef struct {
   function Maybe#(Bit#(16)) fn(Bit#(8) x, Bit#(8) y) f;
} S;

function Maybe#(Bit#(16)) f1(Bit#(8) x, Bit#(8) y) = tagged Valid ({x + 1, y + 1});
function Maybe#(Bit#(16)) f2(Bit#(8) x, Bit#(8) y) = tagged Valid ({x + 2, y + 2});

(* synthesize *)
module sysStaticOpMemoLazyArg(Empty);
   Reg#(Bit#(5)) n <- mkReg(0);
   Reg#(Bit#(8)) a <- mkReg(8'h10);
   Reg#(Bit#(8)) b <- mkReg(8'h20);

   S s1 = S { f: f1 };
   S s2 = S { f: f2 };
   Vector#(2, S) vecA = cons(s1, cons(s2, nil));
   Vector#(2, S) vecB = replicate(s2);

   rule step;
      Bit#(1) idx = n[4];
      S x = vecA[idx];
      S y = vecB[idx];
      for (Integer i = 0; i < 2; i = i + 1)
         x = (n[i] == 1) ? x : ((n[i + 2] == 1) ? x : y);
      Maybe#(Bit#(16)) m = x.f(a, b);
      case (m) matches
         tagged Valid .v: $display("n=%0d v=%h", n, v);
         tagged Invalid: $display("n=%0d none", n);
      endcase
      a <= a + 1;
      n <= n + 1;
      if (n == 31) $finish(0);
   endrule
endmodule
