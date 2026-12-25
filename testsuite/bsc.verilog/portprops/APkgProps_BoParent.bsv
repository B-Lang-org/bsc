// A parent which passes its ports through to a child from another
// package.  The parent's properties ("reg" on put_x and on get) come
// from the child's properties, as recorded in the child's .bo file --
// for Bluesim as for Verilog.

import APkgProps_BoChild::*;

(* synthesize *)
module mkAPkgProps_BoParent (Bo_Ifc);
   Bo_Ifc c <- mkAPkgProps_BoChild;

   method Action put(Bit#(8) x);
      c.put(x);
   endmethod

   method get = c.get;
endmodule
