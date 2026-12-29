// A size argument whose subtraction is below zero.  TMax would hide the
// negative number if it were computed.
interface SizeSubIfc#(numeric type n);
   method Bit#(n) get;
endinterface

(* synthesize *)
module mkSizeSub(SizeSubIfc#(n));
   method get = 5;
endmodule

(* synthesize *)
module sysBadSizeSubBSV(Empty);
   SizeSubIfc#(TMax#(TSub#(3, 4), 8)) c <- mkSizeSub;
   rule r;
      $display("%h", c.get);
      $finish(0);
   endrule
endmodule
