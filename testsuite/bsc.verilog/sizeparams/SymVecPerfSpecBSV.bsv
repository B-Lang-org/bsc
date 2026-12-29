// SymVecPerfSpecBSV: a fold in a method of a module with a perf_spec attribute.
//
// The module under test has a numeric size parameter and is synthesized.
// The expected output is the output of this source compiled with
// -D NOSYNTH, which elaborates the module at each fixed size instead.
import Vector::*;

`ifdef FIXED
typedef 4 NN;
interface SymVecPerfSpecBSVIfc;
   method Bit#(8) sumL(Vector#(NN, Bit#(8)) v);
   method Bit#(8) other();
endinterface
(* synthesize, perf_spec = "sumL < other" *)
module mkSymVecPerfSpecBSV(SymVecPerfSpecBSVIfc);
   function Bit#(8) add8(Bit#(8) a, Bit#(8) b) = a + b;
   method Bit#(8) sumL(Vector#(NN, Bit#(8)) v) = foldl(add8, 0, v);
   method Bit#(8) other() = 1;
endmodule
`else
interface SymVecPerfSpecBSVIfc#(numeric type n);
   method Bit#(8) sumL(Vector#(n, Bit#(8)) v);
   method Bit#(8) other();
endinterface
(* synthesize, perf_spec = "sumL < other" *)
module mkSymVecPerfSpecBSV(SymVecPerfSpecBSVIfc#(n)) provisos (Add#(1, _n, n));
   function Bit#(8) add8(Bit#(8) a, Bit#(8) b) = a + b;
   method Bit#(8) sumL(Vector#(n, Bit#(8)) v) = foldl(add8, 0, v);
   method Bit#(8) other() = 1;
endmodule
`endif

(* synthesize *)
module sysSymVecPerfSpecBSV();
`ifdef FIXED
   SymVecPerfSpecBSVIfc d <- mkSymVecPerfSpecBSV;
`else
   SymVecPerfSpecBSVIfc#(4) d <- mkSymVecPerfSpecBSV;
`endif
   Vector#(4, Bit#(8)) v4 = genWith(fromInteger);
   rule r;
      $display("sumL=%h other=%h", d.sumL(v4), d.other);
      $finish(0);
   endrule
endmodule
