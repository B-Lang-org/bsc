// A value that depends on the size and has no value at the size of the
// instance.  Each variant (-D) has one such value.
interface SpecValueIfc#(numeric type w);
   method Bit#(16) val(Bit#(16) x);
endinterface

(* synthesize *)
module mkBadSpecValue(SpecValueIfc#(w));
`ifdef LOG_ZERO
   // a logarithm of 0
   method val(x) = x + fromInteger(valueOf(TLog#(TSub#(w,2))));
`endif
`ifdef SIZE_DIV_ZERO
   // a size quotient with divisor 0
   method val(x) = x + fromInteger(valueOf(TDiv#(8, TSub#(w,2))));
`endif
`ifdef DATA_DIV_ZERO
   // a data quotient and a data remainder with divisor 0
   Bit#(16) d = fromInteger(valueOf(w)) ^ 2;
   method val(x) = (x / d) + (x % d);
`endif
endmodule

(* synthesize *)
module sysBadSpecValueBSV(Empty);
   SpecValueIfc#(2) u <- mkBadSpecValue;
   Reg#(Bit#(16)) n <- mkReg(100);
   rule r;
      $display("%0d", u.val(n));
      $finish(0);
   endrule
endmodule
