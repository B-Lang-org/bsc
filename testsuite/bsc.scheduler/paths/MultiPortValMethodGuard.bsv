// A value method that reads a two-ported method in its guard and reads
// another entry for its result.  The read in the guard has a port of its
// own, so the ready signal does not select an argument mux.

import MultiPortLookup::*;

interface ReadIfc;
   method Bit#(8) read();
endinterface

(* synthesize *)
module mkMultiPortValMethodGuard (ReadIfc);
   Lookup s <- mkLookup;
   Reg#(Bit#(4)) a2 <- mkReg(1);

   method Bit#(8) read() if (s.f(0) == 0);
      return s.f(a2) + 1;
   endmethod
endmodule
