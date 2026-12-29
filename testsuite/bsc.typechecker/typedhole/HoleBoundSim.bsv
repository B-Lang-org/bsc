package HoleBoundSim;

// A bound "__" is the variable, not a typed hole: the values that are
// read through the name reach the output in both backends.

import HoleBound::*;
import HoleBoundTop::*;

// the imported top-level definition, read without the package name
Bit#(8) top = __;

function Bit#(8) incr(Bit#(8) __);
   return __ + 1;
endfunction

(* synthesize *)
module sysHoleBoundSim(Empty);
   Reg#(Bit#(8)) __ <- mkReg(5);

   rule show;
      $display("incr(5) = %0d, incr(9) = %0d, reg = %0d",
               incr(5), incr(9), __);
      $display("f(5) = %0d, f(9) = %0d, g = %0d, top = %0d, h = %0d, k = %0d",
               f(5), f(9), g, top, h, k);
      $finish(0);
   endrule
endmodule

endpackage
