// Test the display of signed data (the generated code uses $signed)

(* synthesize *)
module sysSigned() ;

   // Use signed data
   Reg#(int) d <- mkReg(-4) ;

   rule check (True ) ;
      d <= d + 1 ;
      $display( "Showing signed data %0d", d );
      if ( d > 8 ) $finish(0) ;
   endrule
endmodule
