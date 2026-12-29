package SizeReqLeaf;

// A size-parameterized module that is instantiated from another package

interface IfcLeafReq#(numeric type n, numeric type m);
   method Bit#(n) f(Bit#(n) x);
   method Bit#(TLog#(m)) g(Bit#(TLog#(m)) x);
endinterface

(* synthesize *)
module mkLeafReq(IfcLeafReq#(n, m));
   method f(x) = x + 1;
   method g(x) = x + fromInteger(valueOf(n));
endmodule

endpackage
