// Each variant, chosen with -D, instantiates a size-parameterized module
// at a size that the module cannot have.

interface IfcW#(numeric type w);
   method Bit#(w) f(Bit#(w) x);
endinterface

// a port of width w: w >= 1
(* synthesize *)
module mkPort(IfcW#(w));
   method f(x) = ~x;
endmodule

interface IfcLg#(numeric type n);
   method Bit#(TLog#(n)) f(Bit#(TLog#(n)) x);
endinterface

// a port of width TLog#(n): TLog#(n) >= 1
(* synthesize *)
module mkLog(IfcLg#(n));
   method f(x) = ~x;
endmodule

interface IfcP#(numeric type w);
   method Bit#(TAdd#(w, 1)) f(Bit#(TAdd#(w, 1)) x);
   method Bool pos;
endinterface

// the static-only module conditional is decided as if w >= 1
(* synthesize *)
module mkAssume(IfcP#(w));
   Reg#(Bool) r <- (valueOf(w) > 0) ? mkReg(True) : mkReg(False);
   method f(x) = ~x;
   method pos = r;
endmodule

// the requirement of the child is a requirement of the parent
(* synthesize *)
module mkParent(IfcP#(v));
   IfcW#(v) u <- mkPort;
   method f(x) = ~x;
   method pos = True;
endmodule

interface IfcSl#(numeric type w);
   method Bit#(8) low(Bit#(w) x);
   method Bit#(w) mix(Bit#(w) x);
endinterface

// constant selects: w >= 8 for the source and w >= 12 for the result
(* synthesize *)
module mkSlice(IfcSl#(w));
   method low(x) = x[7:0];
   method Bit#(w) mix(Bit#(w) x);
      Bit#(16) y = 16'hBEEF;
      Integer hi = 11;
      return x ^ y[hi:0];
   endmethod
endmodule

interface IfcE#(numeric type w);
   method Bit#(TAdd#(w, 1)) f(Bit#(TAdd#(w, 1)) x);
   method Bit#(32) lg;
endinterface

// a size is computed in 64 bits: 63 >= w
(* synthesize *)
module mkExp(IfcE#(w));
   method f(x) = ~x;
   method lg = fromInteger(valueOf(TLog#(TAdd#(TExp#(w), 1))));
endmodule

`ifdef SUB
// the difference is negative for w > 3
(* synthesize *)
module mkSub(IfcP#(w));
   Integer k = 3 - valueOf(w);
   method f(x) = x + fromInteger(k);
   method pos = True;
endmodule
`endif

(* synthesize *)
module sysBadSizeReqBSV(Empty);
`ifdef ZERO_PORT
   IfcW#(0) u <- mkPort;
`endif
`ifdef ZERO_LOG
   IfcLg#(1) u <- mkLog;
`endif
`ifdef ASSUMED_POS
   IfcP#(0) u <- mkAssume;
`endif
`ifdef PARENT
   IfcP#(0) u <- mkParent;
`endif
`ifdef SELECT
   IfcSl#(4) u <- mkSlice;
`endif
`ifdef RESULT
   IfcSl#(8) u <- mkSlice;
`endif
`ifdef EXP
   IfcE#(64) u <- mkExp;
`endif
endmodule
