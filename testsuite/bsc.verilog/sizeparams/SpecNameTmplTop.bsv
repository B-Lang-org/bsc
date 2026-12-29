package SpecNameTmplTop;

import SpecNameTmplA::*;
import SpecNameTmplB::*;

(* synthesize *)
module sysSpecNameTmplTop(Empty);
   NameTmplIfc#(8) a <- mkNameTmpl;
   NameTmplIfc#(4) b <- mkNameTmpl_s_8;
   rule r;
      $display("a=%0d b=%0d", a.val, b.val);
      $finish(0);
   endrule
endmodule

endpackage
