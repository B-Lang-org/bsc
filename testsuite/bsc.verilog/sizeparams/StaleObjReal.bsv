package StaleObjReal;

interface StaleIfc8;
   method Bit#(8) get;
endinterface

(* synthesize *)
module mkStaleObj_s_8(StaleIfc8);
   method Bit#(8) get = 8'd9;
endmodule

(* synthesize *)
module sysStaleObjReal(Empty);
   StaleIfc8 u <- mkStaleObj_s_8;
   rule r;
      $display("real=%0d", u.get);
      $finish(0);
   endrule
endmodule

endpackage
