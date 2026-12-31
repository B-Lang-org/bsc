interface ZeroPortIfc#(numeric type w);
   method Bit#(w) pass(Bit#(w) x);
endinterface

(* synthesize *)
module mkZeroPort(ZeroPortIfc#(w));
   method Bit#(w) pass(Bit#(w) x) = x;
endmodule

(* synthesize *)
module sysBadZeroSpec(Empty);
   ZeroPortIfc#(0) u <- mkZeroPort;
   rule r;
      $display("%0d", u.pass(0));
      $finish(0);
   endrule
endmodule
