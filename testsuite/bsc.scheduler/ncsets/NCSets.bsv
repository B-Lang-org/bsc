import NCSetsChild::*;

// Each method of this module is one method of an instance, so the
// schedule of this module's methods repeats the instances' annotations.

interface NCPair;
   interface NCMeths a;
   interface NCMeths b;
endinterface

(* synthesize, always_ready *)
module sysNCSets (NCPair);
   NCMeths ca <- mkNCChildA;
   NCMeths cb <- mkNCChildB;

   interface a = ca;
   interface b = cb;
endmodule
