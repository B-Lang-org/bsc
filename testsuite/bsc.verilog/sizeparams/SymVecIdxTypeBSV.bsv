// SymVecIdxTypeBSV: select, update and select of a mapped Vector with a dynamic index of
// type Bit#(TLog#(n)); the other cases of the source are Int#(4) (B),
// Bit#(70) (C), UInt#(3) (D) and Bit#(64) (F).
//
// The module under test has a numeric size parameter and is synthesized.
// The expected output is the output of this source compiled with
// -D NOSYNTH, which elaborates the module at each fixed size instead.
`define A
import Vector::*;

`ifdef A
typedef Bit#(TLog#(n)) Idx#(numeric type n);
`endif
`ifdef B
typedef Int#(4) Idx#(numeric type n);
`endif
`ifdef C
typedef Bit#(70) Idx#(numeric type n);
`endif
`ifdef D
typedef UInt#(3) Idx#(numeric type n);
`endif
`ifdef F
typedef Bit#(64) Idx#(numeric type n);
`endif

interface SymVecIdxTypeBSVIfc#(numeric type n);
   method Bit#(8) sel(Vector#(n, Bit#(8)) v, Idx#(n) i);
   method Vector#(n, Bit#(8)) upd(Vector#(n, Bit#(8)) v, Idx#(n) i, Bit#(8) x);
   method Bit#(8) selMap(Vector#(n, Bit#(8)) v, Idx#(n) i);
endinterface

`ifndef NOSYNTH
(* synthesize *)
`endif
module mkSymVecIdxTypeBSV(SymVecIdxTypeBSVIfc#(n)) provisos (Add#(2, _n, n));
   function Bit#(8) inc(Bit#(8) a) = a + 1;
   method Bit#(8) sel(Vector#(n, Bit#(8)) v, Idx#(n) i) = v[i];
   method Vector#(n, Bit#(8)) upd(Vector#(n, Bit#(8)) v, Idx#(n) i, Bit#(8) x);
      Vector#(n, Bit#(8)) r = v;
      r[i] = x;
      return r;
   endmethod
   method Bit#(8) selMap(Vector#(n, Bit#(8)) v, Idx#(n) i) = map(inc, v)[i];
endmodule

(* synthesize *)
module sysSymVecIdxTypeBSV();
   SymVecIdxTypeBSVIfc#(2) q2 <- mkSymVecIdxTypeBSV;
   SymVecIdxTypeBSVIfc#(5) q5 <- mkSymVecIdxTypeBSV;
   SymVecIdxTypeBSVIfc#(16) q16 <- mkSymVecIdxTypeBSV;
   Reg#(Bit#(5)) c <- mkReg(0);
   function Bit#(8) mk(Integer i) = fromInteger(i) * 8'h11 + 8'h11;
   Vector#(2, Bit#(8)) v2 = genWith(mk);
   Vector#(5, Bit#(8)) v5 = genWith(mk);
   Vector#(16, Bit#(8)) v16 = genWith(mk);
   rule r;
      // the index values come from the counter register
      Idx#(2) i2 = unpack(truncate({65'd0, c}));
      Idx#(5) i5 = unpack(truncate({65'd0, c}));
      Idx#(16) i16 = unpack(truncate({65'd0, c}));
      $display("c=%0d n=2 sel=%h selMap=%h upd=%h", c, q2.sel(v2, i2), q2.selMap(v2, i2), pack(q2.upd(v2, i2, 8'hEE)));
      $display("c=%0d n=5 sel=%h selMap=%h upd=%h", c, q5.sel(v5, i5), q5.selMap(v5, i5), pack(q5.upd(v5, i5, 8'hEE)));
      $display("c=%0d n=16 sel=%h selMap=%h upd=%h", c, q16.sel(v16, i16), q16.selMap(v16, i16), pack(q16.upd(v16, i16, 8'hEE)));
      c <= c + 1;
      if (c == 17) $finish(0);
   endrule
endmodule
