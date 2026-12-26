package ReuseTopB;

import ReuseLeaf::*;

(* synthesize *)
module mkReuseTopB (Empty);
   ReuseLeafIfc l <- mkReuseLeaf;
   Reg#(Bit#(8)) n <- mkReg(0);

   rule fin;
      n <= n + 1;
      if (n == 5) begin
         $display("val = %0d", l.val);
         $finish(0);
      end
   endrule
endmodule

endpackage
