package GuardSqueeze;

// A guarded value method returns a packed struct, and a rule of the
// parent consumes it with a strict primitive.  The held pack reaches the
// primitive under the method's guard; squeezing it must keep that guard
// on the rule.

import FIFO::*;

typedef struct { Bit#(4) hi; Bit#(4) lo; } Pair deriving (Bits);

interface Src;
   method Bit#(8) get();
endinterface

module mkSrc(Src);
   FIFO#(Bool) f <- mkFIFO;
   Reg#(Bit#(4)) a <- mkRegU;
   Reg#(Bit#(4)) b <- mkRegU;
   method Bit#(8) get() if (f.first);
      return pack(Pair { hi: a, lo: b });
   endmethod
endmodule

(* synthesize *)
module mkGuardSqueeze(Empty);
   Src src <- mkSrc;
   Reg#(Bit#(8)) s <- mkRegU;
   rule upd;
      s <= src.get + 1;
   endrule
endmodule

endpackage
