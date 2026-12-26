interface Ifc;
   method ActionValue#(Bool)    test();
   method Bool                  peek();
   method ActionValue#(Bit#(5)) take(Bit#(3) n);
endinterface

import "BVI" MOD =
module mkImportActionValue_BVI (Ifc);
   method TEST_OUT test() enable(EN_TEST);
   method PEEK_OUT peek();
   method TAKE_OUT take(TAKE_N) enable(EN_TAKE);

   schedule (test, peek, take) CF (test, peek, take);
endmodule

(* synthesize *)
module mkImportActionValue_Sub (Ifc);
   Reg#(Bit#(5)) rg <- mkReg(0);

   method ActionValue#(Bool) test();
      rg <= rg + 1;
      return (rg == 0);
   endmethod
   method peek = (rg == 1);
   method ActionValue#(Bit#(5)) take(Bit#(3) n);
      rg <= rg + zeroExtend(n);
      return rg;
   endmethod
endmodule

(* synthesize *)
module sysImportActionValue ();
   Ifc m1 <- mkImportActionValue_BVI;
   Ifc m2 <- mkImportActionValue_Sub;
endmodule
