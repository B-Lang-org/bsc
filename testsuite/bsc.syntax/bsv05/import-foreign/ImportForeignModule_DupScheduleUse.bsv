// Repeated SB and SBR annotations on an import that is instantiated

interface Ifc;
   method Bool r;
   method Action a;
   method Action b;
endinterface

import "BVI" VMod =
module mkMod (Ifc);
   method R r();
   method a() enable(EN_A);
   method b() enable(EN_B);
   schedule r CF r;
   schedule a C a;
   schedule b C b;
   // each of these is given twice
   schedule r SB (a, b);
   schedule r SB (a, b);
   schedule a SBR b;
   schedule a SBR b;
endmodule

(* synthesize *)
module sysImportForeignModule_DupScheduleUse ();
   Ifc m <- mkMod;

   // r SB a lets one rule use both
   rule do_a (m.r);
      m.a;
   endrule

   // a SBR b puts this rule after do_a
   rule do_b;
      m.b;
   endrule
endmodule
