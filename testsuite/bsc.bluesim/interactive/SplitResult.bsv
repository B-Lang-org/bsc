import SplitPorts::*;

// A method with a split result, to look up by name in the simulator

typedef struct {
   Bit#(4) a;
   Bit#(8) b;
} Two deriving (Bits);

interface GetTwo;
   method ShallowSplit#(Two) getTwo;
endinterface

(* synthesize *)
module mkSplitResultSub (GetTwo);
   Reg#(Bit#(8)) r <- mkReg(8'h5a);
   method getTwo = tagged ShallowSplit (Two { a: 4'h3, b: r });
endmodule

(* synthesize *)
module mkSplitResult (Empty);
   GetTwo d <- mkSplitResultSub;

   rule show;
      Two t = unShallowSplit(d.getTwo);
      $display("a=%h b=%h", t.a, t.b);
   endrule
endmodule
