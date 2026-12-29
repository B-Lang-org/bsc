import Vector::*;

// An ActionValue method with an implicit condition is called on an
// interface that is selected through an if-DAG whose leaves are dynamic
// selections, so every leaf is reached along several paths.  The
// implicit condition stays with every use of a shared leaf: the rule
// fires in odd cycles only.

interface Sub;
   method ActionValue#(Bit#(8)) get(Bit#(8) x);
endinterface

module mkSub#(Bit#(8) k)(Sub);
   Reg#(Bit#(8)) calls <- mkReg(0);
   Reg#(Bool) rdy <- mkReg(False);

   rule toggle;
      rdy <= !rdy;
   endrule

   method ActionValue#(Bit#(8)) get(Bit#(8) x) if (rdy);
      calls <= calls + 1;
      return x + k + calls;
   endmethod
endmodule

(* synthesize *)
module sysStaticOpMemoMethod(Empty);
   Reg#(Bit#(8)) cycle <- mkReg(0);
   Reg#(Bit#(6)) n <- mkReg(0);
   Reg#(Bit#(8)) r1 <- mkReg(1);

   Sub sA <- mkSub(10);
   Sub sB <- mkSub(100);
   Vector#(2, Sub) vecA = cons(sA, cons(sB, nil));
   Vector#(2, Sub) vecB = cons(sB, cons(sA, nil));

   rule count;
      cycle <= cycle + 1;
   endrule

   rule step;
      Bit#(1) idx = n[4];
      Sub x = vecA[idx];
      Sub y = vecB[idx];
      for (Integer i = 0; i < 2; i = i + 1)
         x = (n[i] == 1) ? x : ((n[i + 2] == 1) ? x : y);
      let v <- x.get(r1);
      $display("cycle=%0d n=%0d v=%0d", cycle, n, v);
      r1 <= r1 + 2;
      n <= n + 1;
      if (n == 31) $finish(0);
   endrule
endmodule
