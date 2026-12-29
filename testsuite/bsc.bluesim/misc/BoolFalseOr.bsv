(* synthesize *)
module sysBoolFalseOr(Empty);
   Reg#(Bool) a <- mkReg(True);
   Reg#(Bool) b <- mkReg(False);
   Reg#(UInt#(2)) step <- mkReg(0);

   rule r;
      Bool u = ?;
      Bool p = (False && a) || b;
      Bool q = b || (a && False);
      Bool s = (!True && a) || b;
      Bool w = (u && a) || b;
      $display("%0d: %b %b %b %b", step, p, q, s, w);
      if (step == 0) begin
         b <= True;
         step <= 1;
      end
      else if (step == 1) begin
         a <= False;
         b <= False;
         step <= 2;
      end
      else begin
         $finish(0);
      end
   endrule
endmodule
