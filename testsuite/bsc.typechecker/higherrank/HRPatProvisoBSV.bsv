typedef struct {
   function Bit#(sa) conv(a x) provisos (Bits#(a, sa));
} Conv;

function Tuple2#(Bit#(1), Bit#(16)) useConv(Conv c);
   case (c) matches
      Conv { conv: .f }: begin
         UInt#(16) u = 16'hBEEF;
         return tuple2(f(True), f(u));
      end
   endcase
endfunction

(* synthesize *)
module sysHRPatProvisoBSV();
   rule run;
      Conv c = Conv { conv: pack };
      match {.b1, .b16} = useConv(c);
      $display("b1=%0h b16=%0h", b1, b16);
      $finish(0);
   endrule
endmodule
