// Bluesim -unspecified-to 0/1/A persistence across compile -> link.
interface UnspecIfc#(numeric type w);
   method Bit#(w) get;
endinterface

(* synthesize *)
module mkUnspecSym(UnspecIfc#(w));
   method Bit#(w) get = ?;
endmodule

(* synthesize *)
module sysUnspecBluesimBSV(Empty);
   UnspecIfc#(8) u8 <- mkUnspecSym;
   UnspecIfc#(70) u70 <- mkUnspecSym;
   rule r;
      $display("u8=%02h u70=%018h", u8.get, u70.get);
      $finish(0);
   endrule
endmodule
