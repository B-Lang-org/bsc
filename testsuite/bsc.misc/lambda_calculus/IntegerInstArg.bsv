(* synthesize *)
module mkIntegerInstArg_Sub #(parameter Integer n) ();
   rule doDisp;
      Bit#(8) n8 = fromInteger(n);
      $display("%d %h", n, n8);
   endrule
endmodule

(* synthesize *)
module sysIntegerInstArg ();
   Integer n = 17;
   Empty i <- mkIntegerInstArg_Sub(n);
endmodule
