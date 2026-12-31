// The submodule executes first, then its rule step, then second.
// The rules early and late never fire together, so only the check of
// rules between methods sees that their calls need late before early,
// against the order that the rule middle gives (G0100).

interface BetweenIfc;
   method Bool   first();
   method Action second();
endinterface

(* synthesize *)
module mkRuleBetweenSub(BetweenIfc);
   Reg#(Bool) r1 <- mkRegU;
   Reg#(Bool) r2 <- mkRegU;
   rule step;
      r1 <= r2;
   endrule
   method Bool first = r1;
   method Action second();
      r2 <= True;
   endmethod
endmodule

(* synthesize *)
module sysRuleBetween(Empty);
   BetweenIfc sub <- mkRuleBetweenSub;
   Reg#(Bool) p <- mkRegU;
   Reg#(Bool) x <- mkRegU;
   Reg#(Bool) y <- mkRegU;

   rule late (p);
      $display(sub.first);
      x <= True;
   endrule

   // after early, before late
   rule middle;
      y <= x;
   endrule

   rule early (!p);
      sub.second;
      $display(y);
   endrule
endmodule
