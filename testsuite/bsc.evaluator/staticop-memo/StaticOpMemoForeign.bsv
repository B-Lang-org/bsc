import Vector::*;

// A foreign ActionValue call and a system task in a function field that
// is selected through an if-DAG whose leaves are dynamic selections, so
// every leaf is reached along several paths.  Each path that performs
// the ActionValue needs its own call.  (The time is rounded so that both
// simulators print the same number.)

typedef struct {
   function ActionValue#(Bit#(8)) fn(Bit#(8) x) f;
} S;

(* synthesize *)
module sysStaticOpMemoForeign(Empty);
   Reg#(Bit#(8)) n     <- mkReg(0);
   Reg#(Bit#(8)) r1    <- mkReg(1);
   Reg#(Bit#(8)) total <- mkReg(0);

   function ActionValue#(Bit#(8)) f1(Bit#(8) x) =
      actionvalue
         let t <- $stime;
         Bit#(32) cyc = (t + 5) / 10;
         $display("f1 x=%0d cycle=%0d", x, cyc);
         return x + truncate(cyc);
      endactionvalue;
   function ActionValue#(Bit#(8)) f2(Bit#(8) x) =
      actionvalue
         let t <- $stime;
         Bit#(32) cyc = (t + 5) / 10;
         $display("f2 x=%0d cycle=%0d", x, cyc);
         return x + 100 + truncate(cyc);
      endactionvalue;

   S s1 = S { f: f1 };
   S s2 = S { f: f2 };
   Vector#(2, S) vecA = cons(s1, cons(s2, nil));
   Vector#(2, S) vecB = cons(s2, cons(s1, nil));

   rule step;
      Bit#(1) idx = n[4];
      S x = vecA[idx];
      S y = vecB[idx];
      for (Integer i = 0; i < 2; i = i + 1)
         x = (n[i] == 1) ? x : ((n[i + 2] == 1) ? x : y);
      let v <- x.f(r1);
      $display("n=%0d v=%0d total=%0d", n, v, total);
      total <= total + v;
      r1 <= r1 + 2;
      n <= n + 1;
      if (n == 31) $finish(0);
   endrule
endmodule
