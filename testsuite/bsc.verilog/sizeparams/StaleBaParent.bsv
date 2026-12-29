package StaleBaParent;

import StaleBaChild::*;

(* synthesize *)
module sysStaleBaParent(Empty);
   StaleChildIfc#(4) c <- mkStaleChild;
   rule r;
      $display("%h", c.get);
      $finish(0);
   endrule
endmodule

endpackage
