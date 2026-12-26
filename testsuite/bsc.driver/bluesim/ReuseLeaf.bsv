package ReuseLeaf;

interface ReuseLeafIfc;
   method Bit#(8) val;
endinterface

// With MORE_STATE the module has the same interface and more state,
// so the class generated for it has a different size
(* synthesize *)
module mkReuseLeaf (ReuseLeafIfc);
`ifdef MORE_STATE
   Reg#(Bit#(64)) pad0 <- mkReg(64'hAAAAAAAAAAAAAAAA);
   Reg#(Bit#(64)) pad1 <- mkReg(64'hBBBBBBBBBBBBBBBB);
`endif
   Reg#(Bit#(8)) r <- mkReg(3);
`ifdef MORE_STATE
   Reg#(Bit#(64)) pad2 <- mkReg(64'hCCCCCCCCCCCCCCCC);
`endif

   rule up;
      r <= r + 1;
`ifdef MORE_STATE
      pad0 <= pad0 + 1;
      pad1 <= pad1 ^ pad0;
      pad2 <= pad2 + pad1;
`endif
   endrule

   method val = r;
endmodule

endpackage
