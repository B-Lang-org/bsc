import SplitPorts::*;

typedef struct {
   Bit#(4) a;
   Bit#(8) b;
} Two deriving (Bits);

interface GetTwo;
   method ShallowSplit#(Two) getTwo;
endinterface

(* synthesize *)
module sysSplitResult (GetTwo);
   Reg#(Bit#(8)) r <- mkReg(8'h5a);

   rule count;
      r <= r + 1;
   endrule

   method getTwo = tagged ShallowSplit (Two { a: 4'h3, b: r });
endmodule
