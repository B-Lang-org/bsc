// Fixture for -elab-only with -u and an include file: the test changes
// the time of the include file between two compiles

`include "ElabOnlyInc.inc"

(* synthesize *)
module sysEInc(Empty);
   Reg#(Bit#(8)) rg <- mkReg(`ELAB_ONLY_INC_VAL);
   rule done;
      $display("rg = %0d", rg);
      $finish(0);
   endrule
endmodule
