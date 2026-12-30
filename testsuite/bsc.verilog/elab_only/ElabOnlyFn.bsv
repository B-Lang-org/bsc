// Functions under -elab-only: a noinline function (a module of its own)
// and an imported C function (VPI wrapper files)

import "BDPI" function Bit#(8) elab_only_cinc(Bit#(8) x);

(* noinline *)
function Bit#(8) elabOnlyIncr(Bit#(8) x);
   return x + 1;
endfunction

(* synthesize *)
module sysEFn(Empty);
   Reg#(Bit#(8)) rg <- mkReg(1);
   rule done;
      $display("%0d %0d", elabOnlyIncr(rg), elab_only_cinc(rg));
      $finish(0);
   endrule
endmodule
