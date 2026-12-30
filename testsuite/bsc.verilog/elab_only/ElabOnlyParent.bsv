// Parent package for the two-package -elab-only test: its port put_x
// only feeds the child's unused port

import ElabOnlyChild::*;

(* synthesize *)
module mkEParent(EChildIfc);
   EChildIfc c <- mkEChild;
   method Action put(Bit#(8) x);
      c.put(x);
   endmethod
   method Bit#(8) get = c.get;
endmodule
