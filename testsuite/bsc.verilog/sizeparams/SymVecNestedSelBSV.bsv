// SymVecNestedSelBSV: dynamic selection of a nested Vector element (both coordinates).
//
// The module under test has a numeric size parameter and is synthesized.
// The expected output is the output of this source compiled with
// -D NOSYNTH, which elaborates the module at each fixed size instead.
import Vector::*;

typedef Vector#(2, Vector#(2, Bit#(8))) Mat;

interface SymVecNestedSelBSVIfc#(numeric type n);
   method Mat sel(Vector#(n, Mat) v, Bit#(4) idx);
   method Mat fld(Vector#(n, Mat) v);
endinterface

`ifndef NOSYNTH
(* synthesize *)
`endif
module mkSymVecNestedSelBSV(SymVecNestedSelBSVIfc#(n)) provisos (Add#(1, _n, n));
   method Mat sel(Vector#(n, Mat) v, Bit#(4) idx) = v[idx];
   method Mat fld(Vector#(n, Mat) v);
      function Mat pick(Mat acc, Mat x) = (x[0][0] > acc[0][0]) ? x : acc;
      return foldl(pick, replicate(replicate(0)), v);
   endmethod
endmodule

(* synthesize *)
module sysSymVecNestedSelBSV();
   SymVecNestedSelBSVIfc#(2) d <- mkSymVecNestedSelBSV;
   Reg#(Bit#(4)) c <- mkReg(0);
   function Mat mk(Bit#(8) b) = cons(cons(b + 1, cons(b + 2, nil)), cons(cons(b + 3, cons(b + 4, nil)), nil));
   Vector#(2, Mat) v2 = cons(mk(8'h10), cons(mk(8'h20), nil));
   rule r;
      $display("c=%0d sel=%h fld=%h", c, pack(d.sel(v2, c)), pack(d.fld(v2)));
      c <= c + 1;
      if (c == 1) $finish(0);
   endrule
endmodule
