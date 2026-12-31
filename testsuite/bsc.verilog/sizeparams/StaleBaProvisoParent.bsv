package StaleBaProvisoParent;

import StaleBaProvisoChild::*;

(* synthesize *)
module sysStaleBaProvisoParent(Empty);
   StaleProvisoIfc#(2) c <- mkStaleProvisoChild;
   rule r;
      $display("%h", c.tag);
      $finish(0);
   endrule
endmodule

endpackage
