// The properties in the port table (such as "reg" and "unused") for an input
// that is passed to one field of a submodule method with a split argument.

import SplitPorts::*;

typedef struct {
   Bit#(8) a;
   Bit#(8) b;
} S deriving (Bits);

interface Leaf;
   method Action put(ShallowSplit#(S) s);
endinterface

interface Mid;
   method Action put(Bit#(8) x);
endinterface

(* synthesize *)
module mkSplitPortPropsLeaf(Leaf);
   Reg#(Bit#(16)) r <- mkReg(0);
   method Action put(ShallowSplit#(S) s);
      S v = unShallowSplit(s);
      r <= {v.a, v.b};
   endmethod
endmodule

(* synthesize *)
module mkSplitPortPropsMid(Mid);
   Leaf l <- mkSplitPortPropsLeaf;
   method Action put(Bit#(8) x);
      l.put(tagged ShallowSplit (S { a: x, b: 8'h5a }));
   endmethod
endmodule
