import SplitPorts::*;

// An ActionValue method whose split result has fewer than 64 bits, called
// under a condition.  In Bluesim the result needs an undefined value for the
// cycles in which the method is not called.

typedef struct {
   Bit#(4) a;
   Bit#(8) b;
} Two deriving (Bits);

interface Next;
   method ActionValue#(ShallowSplit#(Two)) next();
endinterface

(* synthesize *)
module mkSplitActionValueCondSub (Next);
   Reg#(Bit#(8)) r <- mkReg(8'h5a);

   method ActionValue#(ShallowSplit#(Two)) next();
      r <= r + 1;
      return tagged ShallowSplit (Two { a: 4'h3, b: r });
   endmethod
endmodule

(* synthesize *)
module sysSplitActionValueCond (Empty);
   Next d <- mkSplitActionValueCondSub;
   Reg#(Bit#(4)) c <- mkReg(0);

   rule go;
      c <= c + 1;
      if (c[0] == 1) begin
         let t <- d.next;
         Two u = unShallowSplit(t);
         $display("%0d: a=%h b=%h", c, u.a, u.b);
      end
      if (c == 6) $finish(0);
   endrule
endmodule
