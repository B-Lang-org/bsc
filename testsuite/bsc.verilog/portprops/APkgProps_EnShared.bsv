// Two methods make the same unconditional call to an always-enabled
// method of a submodule.  The scheduler shares the call, so the
// submodule's enable is the OR of the two methods' enables: neither
// enable is "inhigh" by itself, and a parent may call just one method.

interface EnShared_Sub;
   (* always_enabled *)
   method Action tick;
endinterface

(* synthesize *)
module mkAPkgProps_EnShared_Sub (EnShared_Sub);
   Reg#(Bit#(8)) r <- mkReg(0);

   method Action tick;
      r <= r + 1;
   endmethod
endmodule

interface EnShared_Mid;
   method Action a;
   method Action b;
endinterface

(* synthesize *)
module mkAPkgProps_EnShared_Mid (EnShared_Mid);
   EnShared_Sub s <- mkAPkgProps_EnShared_Sub;

   method Action a;
      s.tick;
   endmethod

   method Action b;
      s.tick;
   endmethod
endmodule

(* synthesize *)
module sysAPkgProps_EnShared (Empty);
   EnShared_Mid m <- mkAPkgProps_EnShared_Mid;

   rule drive;
      m.a;
   endrule
endmodule
