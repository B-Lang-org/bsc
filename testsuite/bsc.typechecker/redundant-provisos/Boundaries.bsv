package Boundaries;

// Synthesis and noinline boundaries and foreign function imports are not
// checked.

(* synthesize *)
module mkSynth(Reg#(a)) provisos (Bits#(a, sa), Arith#(a));
   Reg#(a) r <- mkRegU;
   return r;
endmodule

(* noinline *)
function a idf(a x) provisos (Bits#(a, sa), Arith#(a));
   return x;
endfunction

import "BDPI" function Bit#(32) c_id(t x) provisos (Bits#(t, 32), Eq#(t));

endpackage
