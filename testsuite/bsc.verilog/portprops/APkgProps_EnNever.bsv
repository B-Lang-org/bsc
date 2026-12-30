// A method which only forwards an unconditional call to an
// always-enabled method of a submodule: its enable is the submodule's
// enable, so it is deduced "inhigh".  The deduction is recorded for
// every backend, so a parent which never calls the method is an error
// (G0066) for Bluesim as well as for Verilog, and a parent which calls
// it only in some cycles gets the same warning as the forwarding
// module itself (G0015).

interface EnNever_Sub;
   (* always_enabled *)
   method Action tick;
endinterface

(* synthesize *)
module mkAPkgProps_EnNever_Sub (EnNever_Sub);
   Reg#(Bit#(8)) r <- mkReg(0);

   method Action tick;
      r <= r + 1;
   endmethod
endmodule

interface EnNever_Mid;
   method Action go;
endinterface

(* synthesize *)
module mkAPkgProps_EnNever_Mid (EnNever_Mid);
   EnNever_Sub s <- mkAPkgProps_EnNever_Sub;

   method Action go;
      s.tick;
   endmethod
endmodule

(* synthesize *)
module sysAPkgProps_EnSome (Empty);
   EnNever_Mid m <- mkAPkgProps_EnNever_Mid;
   Reg#(Bool) c <- mkReg(False);

   rule flip;
      c <= !c;
   endrule

   rule drive (c);
      m.go;
   endrule
endmodule

(* synthesize *)
module sysAPkgProps_EnNever (Empty);
   EnNever_Mid m <- mkAPkgProps_EnNever_Mid;
endmodule
