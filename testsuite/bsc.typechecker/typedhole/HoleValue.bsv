package HoleValue;

// A typed hole is a dont-care value: it gives the same value as "?"
// in both backends.

(* synthesize *)
module sysHoleValue(Empty);
   Reg#(Bit#(8)) a <- mkReg(__);
   Reg#(Bit#(8)) b <- mkReg(?);

   rule show;
      Bit#(8) c = __;
      Bit#(8) d = ?;
      $display("hole = %h, dont-care = %h", a, b);
      $display("hole = %h, dont-care = %h", c, d);
      $finish(0);
   endrule
endmodule

endpackage
