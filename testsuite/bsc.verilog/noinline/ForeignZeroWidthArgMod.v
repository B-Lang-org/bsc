// Hand-written module for ForeignZeroWidthArg.bs.
// The result shows both parameter values and the second argument.
module ForeignZeroWidthArgMod(a, b, o);

   parameter n = 1;
   parameter m = 1;

   // a port cannot have zero bits: for n = 0 the port has one bit, and
   // the instance leaves it unconnected
   input  [(n > 0 ? n : 1) - 1 : 0] a;
   input  [m - 1 : 0] b;
   output [15 : 0]    o;

   assign o = (n * 256) + (m * 16) + b;

endmodule // ForeignZeroWidthArgMod
