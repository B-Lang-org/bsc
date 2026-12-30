import HoleClassDefault::*;
import HoleBoundTop::*;

// This package has a variable named "__" in scope (from HoleBoundTop)
// and an instance that takes a default with a typed hole from another
// package.  The default stays a dont-care value: it does not pick up
// the variable of this package.

typedef struct { Bool b; } T deriving (Bits);

instance C#(T);
   function Bit#(4) cname(T x) = 3;
endinstance

(* synthesize *)
module sysHoleClassDefaultSim();
   rule show;
      $display("variable = %h, default = %h", __, cval(T { b: True }));
      $finish(0);
   endrule
endmodule
