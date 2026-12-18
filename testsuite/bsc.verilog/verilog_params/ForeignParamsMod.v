
// Hand-written module for ForeignParams.bs.  The parameters are declared
// in another order (ow, iw) than the type variables of the foreign
// declarations occur (iw, ow), so an instance that passed the values by
// position would exchange them.
module ForeignParamsMod(i, o);

   parameter ow = 16;
   parameter iw = 8;

   input  [iw - 1 : 0] i;
   output [ow - 1 : 0] o;

   // the result shows both parameter values and the argument
   assign o = (iw * 65536) + (ow * 256) + i;

endmodule // ForeignParamsMod
