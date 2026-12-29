// The schedule dump of each module lists the relation of every pair of
// methods, so comparing the two dumps covers every schedule annotation of
// vMkCounter and of vMkUnsafeCounter in Counter.bs.

import Counter::*;

(* synthesize, always_ready *)
module sysCounterMethodSched(Counter#(8));
   Counter#(8) c <- mkCounter(0);
   return c;
endmodule

(* synthesize, always_ready *)
module sysUnsafeCounterMethodSched(Counter#(8));
   Counter#(8) c <- mkUnsafeCounter(0);
   return c;
endmodule
