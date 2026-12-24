// The dump of the no-conflict sets (-trace-ncsets) for two instances of
// a module with one annotation of each kind.

interface NCFour;
   method Action cf();
   method Action sb();
   method Action sbr();
   method Action c();
endinterface

import "BVI" NCFour =
module mkNCFour (NCFour);
   method cf() enable(EN_cf);
   method sb() enable(EN_sb);
   method sbr() enable(EN_sbr);
   method c() enable(EN_c);
   schedule (cf) CF (cf, sb, sbr);
   schedule (sb) SB (sbr);
   schedule (sb) SBR (sb);
   schedule (sbr) SBR (sbr);
   schedule (c) C (c, cf, sb, sbr);
endmodule

(* synthesize *)
module sysNCSetsDump ();
   NCFour x <- mkNCFour;
   NCFour y <- mkNCFour;

   rule r;
      x.cf;
      y.c;
   endrule
endmodule
