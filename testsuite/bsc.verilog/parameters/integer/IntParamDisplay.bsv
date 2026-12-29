// Parameters are plain bits in Verilog.  Whether a system task prints a value
// as signed depends only on its Bluespec type.
(* synthesize *)
module mkIntParamDisplaySub #(parameter Integer n, parameter Int#(32) m,
                              parameter Bit#(32) mask)(Empty);
   Bit#(32) b = fromInteger(n);
   UInt#(32) u = fromInteger(n);
   Int#(32) i = fromInteger(n);
   Bit#(8) b8 = fromInteger(n);
   Reg#(Bool) c <- mkReg(True);

   rule r;
      $display("%0d %0d %0d %0d %0h", b, u, i, b8, b);
      $display("%0d %0d", b + 1, c ? b : 0);
      $display("%0d %0d %0d %0d", n, m, pack(m), mask);
      $finish(0);
   endrule
endmodule

(* synthesize *)
module sysIntParamDisplay(Empty);
   Empty m <- mkIntParamDisplaySub(-5, -7, '1);
endmodule
