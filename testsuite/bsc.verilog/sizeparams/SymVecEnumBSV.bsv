// SymVecEnumBSV: an enum with sparse encodings as element and accumulator type.
//
// The module under test has a numeric size parameter and is synthesized.
// The expected output is the output of this source compiled with
// -D NOSYNTH, which elaborates the module at each fixed size instead.
`define SEL
`define FLD
import Vector::*;

typedef enum { A = 0, B = 4 } E deriving (Bits, Eq);

interface SymVecEnumBSVIfc#(numeric type n);
`ifdef SEL
   method E sel(Vector#(n, E) v, Bit#(4) idx);
`endif
`ifdef FLD
   method E fld(Vector#(n, E) v);
`endif
endinterface

`ifndef NOSYNTH
(* synthesize *)
`endif
module mkSymVecEnumBSV(SymVecEnumBSVIfc#(n)) provisos (Add#(1, _n, n));
`ifdef SEL
   method E sel(Vector#(n, E) v, Bit#(4) idx) = v[idx];
`endif
`ifdef FLD
   method E fld(Vector#(n, E) v);
      function E pick(E acc, E x) = (x == B) ? x : acc;
      return foldl(pick, A, v);
   endmethod
`endif
endmodule

(* synthesize *)
module sysSymVecEnumBSV();
   SymVecEnumBSVIfc#(3) d <- mkSymVecEnumBSV;
   Reg#(Bit#(3)) c <- mkReg(0);
   Vector#(3, E) v3 = cons(A, cons(B, cons(A, nil)));
   Vector#(3, E) va = replicate(A);
   rule r;
`ifdef SEL
      $display("c=%0d sel=%b", c, pack(d.sel(v3, zeroExtend(c))));
`endif
`ifdef FLD
      $display("c=%0d fld=%b", c, pack(d.fld(c[0] == 1 ? v3 : va)));
`endif
      c <= c + 1;
      if (c == 2) $finish(0);
   endrule
endmodule
