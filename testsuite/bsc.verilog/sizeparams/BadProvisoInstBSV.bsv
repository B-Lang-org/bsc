import ProvisoCallersBSV::*;

// The sizes of this instance do not satisfy the proviso of the imported
// module: 5 + 4 is not 8.
(* synthesize *)
module sysBadProvisoInstBSV (Empty);
   CatIfc#(8, 5) c <- mkCatChild;
   rule r;
      $display("c=%h", c.hi(5'h1c));
      $finish(0);
   endrule
endmodule
