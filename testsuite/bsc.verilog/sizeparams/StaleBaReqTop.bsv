package StaleBaReqTop;

import StaleBaReq::*;

(* synthesize *)
module sysStaleBaReqTop(Empty);
   StaleReqIfc#(4) u <- mkStaleReq;
   rule r;
      $display("%h %h", u.get(5), u.low(5));
      $finish(0);
   endrule
endmodule

endpackage
