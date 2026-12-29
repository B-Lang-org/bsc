// The default values of the size parameters in the generated Verilog satisfy
// the provisos and give each port a width of at least 1, also when a value
// is beyond 32 bits or is found only by a search.

interface DefExpIfc#(numeric type e);
   method Bit#(8) tag;
   method Bit#(TLog#(TAdd#(e, 1))) sm;
endinterface

(* synthesize *)
module mkDefExp (DefExpIfc#(e)) provisos (Add#(32, k, e), Log#(TExp#(e), le));
   method tag = fromInteger(valueOf(le));
   method sm = 0;
endmodule

interface DefSquareIfc#(numeric type w);
   method Bit#(8) tag;
   method Bit#(TLog#(TAdd#(w, 1))) sm;
endinterface

(* synthesize *)
module mkDefSquare (DefSquareIfc#(w)) provisos (Add#(65536, k, w), Mul#(w, w, sq));
   method tag = 8'h11;
   method sm = 0;
endmodule

interface DefBigIfc#(numeric type w);
   method Bit#(TSub#(w, 3000000000)) val;
endinterface

(* synthesize *)
module mkDefBig (DefBigIfc#(w));
   method val = 0;
endmodule

interface DefLowerIfc#(numeric type w);
   method Bit#(TLog#(w)) val;
endinterface

(* synthesize *)
module mkDefLower (DefLowerIfc#(w)) provisos (Add#(1073741824, k, w), Add#(8, a__, w));
   method val = 0;
endmodule

interface DefProductIfc#(numeric type a, numeric type b, numeric type c, numeric type d);
   method Bit#(TLog#(TAdd#(a, 1))) fa;
   method Bit#(TLog#(TAdd#(b, 1))) fb;
   method Bit#(c) fc;
   method Bit#(d) fd;
endinterface

(* synthesize *)
module mkDefProduct (DefProductIfc#(a, b, c, d)) provisos (Mul#(a, b, 2000000000));
   method fa = 0;
   method fb = 0;
   method fc = 0;
   method fd = 0;
endmodule

interface DefArgIfc#(numeric type w);
   method Bit#(w) val;
endinterface

// The width of a parameter argument is also at least 1 at the default
(* synthesize *)
module mkDefLogArg#(parameter Bit#(TLog#(w)) p) (DefArgIfc#(w));
   method val = 0;
endmodule

(* synthesize *)
module mkDefSubArg#(parameter Bit#(TSub#(w, 4)) cfg) (DefArgIfc#(w)) provisos (Add#(4, k, w));
   method val = 0;
endmodule
