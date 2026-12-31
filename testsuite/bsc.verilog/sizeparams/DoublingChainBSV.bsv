// A chain of provisos in which each size is twice the one before it.  The
// compiler has to keep the last size as one product, not as a sum with
// 2^40 terms.

interface DoublingIfc#(numeric type x0);
   method Bit#(x0) val;
   method Bit#(64) top;
endinterface

(* synthesize *)
module mkDoublingChain (DoublingIfc#(x0))
   provisos (Add#(x0, x0, x1), Add#(x1, x1, x2), Add#(x2, x2, x3), Add#(x3, x3, x4),
             Add#(x4, x4, x5), Add#(x5, x5, x6), Add#(x6, x6, x7), Add#(x7, x7, x8),
             Add#(x8, x8, x9), Add#(x9, x9, x10), Add#(x10, x10, x11), Add#(x11, x11, x12),
             Add#(x12, x12, x13), Add#(x13, x13, x14), Add#(x14, x14, x15), Add#(x15, x15, x16),
             Add#(x16, x16, x17), Add#(x17, x17, x18), Add#(x18, x18, x19), Add#(x19, x19, x20),
             Add#(x20, x20, x21), Add#(x21, x21, x22), Add#(x22, x22, x23), Add#(x23, x23, x24),
             Add#(x24, x24, x25), Add#(x25, x25, x26), Add#(x26, x26, x27), Add#(x27, x27, x28),
             Add#(x28, x28, x29), Add#(x29, x29, x30), Add#(x30, x30, x31), Add#(x31, x31, x32),
             Add#(x32, x32, x33), Add#(x33, x33, x34), Add#(x34, x34, x35), Add#(x35, x35, x36),
             Add#(x36, x36, x37), Add#(x37, x37, x38), Add#(x38, x38, x39), Add#(x39, x39, x40));
   method val = 0;
   method top = fromInteger(valueOf(x40));
endmodule

(* synthesize *)
module sysDoublingChainBSV (Empty);
   DoublingIfc#(3) d3 <- mkDoublingChain;
   DoublingIfc#(5) d5 <- mkDoublingChain;
   rule r;
      $display("top=%h,%h", d3.top, d5.top);
      $finish(0);
   endrule
endmodule
