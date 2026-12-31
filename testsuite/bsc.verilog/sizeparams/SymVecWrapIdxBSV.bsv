// SymVecWrapIdxBSV: a dynamic index made from a size expression that wraps at the index
// width.
//
// The module under test has a numeric size parameter and is synthesized.
// The expected output is the output of this source compiled with
// -D NOSYNTH, which elaborates the module at each fixed size instead.
import Vector::*;

interface SymVecWrapIdxBSVIfc#(numeric type n);
   method Bit#(8) selWrap(Vector#(n, Bit#(8)) v);
   method Vector#(n, Bit#(8)) updWrap(Vector#(n, Bit#(8)) v, Bit#(8) x);
endinterface

`ifndef NOSYNTH
(* synthesize *)
`endif
module mkSymVecWrapIdxBSV(SymVecWrapIdxBSVIfc#(n)) provisos (Add#(4, _n, n));
   method Bit#(8) selWrap(Vector#(n, Bit#(8)) v);
      Bit#(2) j = fromInteger(valueOf(n) - 5);
      return v[j];
   endmethod
   method Vector#(n, Bit#(8)) updWrap(Vector#(n, Bit#(8)) v, Bit#(8) x);
      Bit#(2) j = fromInteger(valueOf(n) - 5);
      Vector#(n, Bit#(8)) v1 = v;
      v1[j] = x;
      return v1;
   endmethod
endmodule

(* synthesize *)
module sysSymVecWrapIdxBSV();
   SymVecWrapIdxBSVIfc#(4) d4 <- mkSymVecWrapIdxBSV;
   SymVecWrapIdxBSVIfc#(5) d5 <- mkSymVecWrapIdxBSV;
   SymVecWrapIdxBSVIfc#(6) d6 <- mkSymVecWrapIdxBSV;
   Vector#(4, Bit#(8)) v4 = genWith(fromInteger);
   Vector#(5, Bit#(8)) v5 = genWith(fromInteger);
   Vector#(6, Bit#(8)) v6 = genWith(fromInteger);
   rule r;
      $display("n=4 sel=%h upd=%h", d4.selWrap(map(\+ (8'h40), v4)), pack(d4.updWrap(v4, 8'hEE)));
      $display("n=5 sel=%h upd=%h", d5.selWrap(map(\+ (8'h50), v5)), pack(d5.updWrap(v5, 8'hEE)));
      $display("n=6 sel=%h upd=%h", d6.selWrap(map(\+ (8'h60), v6)), pack(d6.updWrap(v6, 8'hEE)));
      $finish(0);
   endrule
endmodule
