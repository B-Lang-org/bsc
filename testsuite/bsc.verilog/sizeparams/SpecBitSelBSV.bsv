// A dynamic bit select whose index is wider than the logarithm of the width
// and can be at or above the width.
interface BitSelIfc#(numeric type w);
   method Bit#(1) sel(Bit#(w) a, Bit#(8) i);
endinterface

(* synthesize *)
module mkBitSel(BitSelIfc#(w));
   method sel(a, i) = a[i];
endmodule

(* synthesize *)
module sysSpecBitSelBSV(Empty);
   BitSelIfc#(5) b5 <- mkBitSel;
   BitSelIfc#(8) b8 <- mkBitSel;
   Reg#(Bit#(8)) n <- mkReg(0);
   rule show;
      $display("%d %b %b", n, b5.sel(5'b10110, n), b8.sel(8'b10110101, n));
      n <= n + 1;
      if (n == 19) $finish(0);
   endrule
endmodule
