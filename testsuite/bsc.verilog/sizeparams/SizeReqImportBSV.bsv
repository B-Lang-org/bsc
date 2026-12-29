package SizeReqImportBSV;

import SizeReqLeaf::*;

(* synthesize *)
module sysSizeReqImportBSV(Empty);
   IfcLeafReq#(3, 4) a <- mkLeafReq;
   IfcLeafReq#(1, 70) b <- mkLeafReq;
   rule r;
      $display("a: f=%0d g=%0d", a.f(7), a.g(1));
      $display("b: f=%0d g=%0d", b.f(1), b.g(126));
      $finish(0);
   endrule
endmodule

endpackage
