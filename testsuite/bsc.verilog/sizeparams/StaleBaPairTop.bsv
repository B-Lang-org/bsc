package StaleBaPairTop;

import StaleBaPair::*;

(* synthesize *)
module sysStaleBaPairTop(Empty);
   StalePairIfc#(8, 16) p <- mkStalePair;
   rule r;
      $display("%h %h", p.first, p.second);
      $finish(0);
   endrule
endmodule

endpackage
