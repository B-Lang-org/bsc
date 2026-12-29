// An Integer chosen by a register of another clock domain: the use of that
// register must be reported (G0007) also when the arithmetic on the Integer
// cancels.

import Clocks::*;

interface CrossIfc#(numeric type w);
   method Bit#(w) get;
endinterface

(* synthesize *)
module mkBadSymClockCross#(Clock c2, Reset r2)(CrossIfc#(w))
   provisos (Add#(1, _w, w));
   Reg#(Bool)    other <- mkReg(False, clocked_by c2, reset_by r2);
   Reg#(Bit#(w)) rg    <- mkReg(0);
   rule r;
      Integer k = other ? 1 : 2;
      rg <= fromInteger(k - k) + 1;
   endrule
   method get = rg;
endmodule
