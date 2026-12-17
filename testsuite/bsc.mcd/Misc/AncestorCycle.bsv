// The ancestor annotations of an imported module can have a cycle
// (here, "a" and "b" are each declared to be an ancestor of the other).
// Test that a search of the relationships still ends.

interface ThreeClocks;
   interface Clock a;
   interface Clock b;
   interface Clock c;
endinterface

import "BVI" ThreeClocks =
module mk3ClocksCycle(ThreeClocks);
   default_clock no_clock;
   default_reset no_reset;
   output_clock a(CLK_a);
   output_clock b(CLK_b);
   output_clock c(CLK_c);

   ancestor(a,b);
   ancestor(b,a);
   same_family(a,c);
endmodule

(* synthesize *)
module sysAncestorCycle();

   ThreeClocks x <- mk3ClocksCycle;

   rule test;
      // "c" is in the family of "a" and "b", but neither is its ancestor
      if (isAncestor(x.a, x.b) && isAncestor(x.b, x.a) &&
          sameFamily(x.a, x.c) &&
          !isAncestor(x.a, x.c) && !isAncestor(x.b, x.c) &&
          !isAncestor(x.c, x.a) && !isAncestor(x.c, x.b))
         $display("cycle pass");
      else
         $display("cycle fail");

      $finish(0);
   endrule

endmodule
