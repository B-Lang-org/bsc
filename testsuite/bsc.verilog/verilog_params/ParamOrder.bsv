package ParamOrder ;

interface Ptest_Ifc;
   method Action go() ;
endinterface

import "BVI" Param =
module  mkParam#(Integer a, Integer b, Integer c)( Ptest_Ifc) ;

   default_clock (CLK) ;
   default_reset ()  ;

   // Parameters are passed by name, so the order here need not be the
   // order of the Verilog declarations (Param.v has C, A, B)
   parameter A = a;
   parameter B = b;
   parameter C = c;

   method go()  enable(GO) ready(RDY_GO);

endmodule


(* synthesize *)
module sysParamOrder() ;
   Ptest_Ifc  dut <- mkParam(1, 10 , 1000);

   rule fire ;
      dut.go ;
   endrule
endmodule

endpackage
