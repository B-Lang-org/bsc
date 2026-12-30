// A method whose enable is also read by logic which folds to a
// constant, in a hierarchy simulated on both backends with -keep-fires.
//
// The method "go" calls an always-enabled method of a submodule and
// shares a register write with the rule "r".  The rule fires exactly
// when the method is not called, so the register's enable is
// (WILL_FIRE_r || EN_go), which is constant: at the default settings
// only the always-enabled call refers to the method's enable.  With
// -keep-fires the WILL_FIRE signals are preserved and that expression
// stays in the netlist.  So the enable must not be deduced "inhigh":
// the instantiating module leaves an "inhigh" enable unconnected, and
// the register would then never be written in the generated Verilog.

interface EnKeep_Sub;
   (* always_enabled *)
   method Action tick;
endinterface

(* synthesize *)
module mkAPkgProps_EnKeep_Sub (EnKeep_Sub);
   Reg#(Bit#(8)) n <- mkReg(0);

   method Action tick;
      n <= n + 1;
   endmethod
endmodule

interface EnKeep_Mid;
   method Action go;
   method Bit#(8) out;
endinterface

(* synthesize *)
module mkAPkgProps_EnKeep_Mid (EnKeep_Mid);
   EnKeep_Sub s <- mkAPkgProps_EnKeep_Sub;
   Reg#(Bit#(8)) rg <- mkReg(0);

   Action act = action
                   rg <= rg + 1;
                endaction;

   rule r;
      act;
   endrule

   method Action go;
      s.tick;
      act;
   endmethod

   method out = rg;
endmodule

interface EnKeep_Top;
   method Bit#(8) out;
endinterface

(* synthesize *)
module mkAPkgProps_EnKeep_Top (EnKeep_Top);
   EnKeep_Mid m <- mkAPkgProps_EnKeep_Mid;

   rule drive;
      m.go;
   endrule

   method out = m.out;
endmodule

(* synthesize *)
module sysAPkgProps_EnKeep (Empty);
   EnKeep_Top top <- mkAPkgProps_EnKeep_Top;
   Reg#(Bit#(4)) k <- mkReg(0);

   rule show;
      $display("out = %h", top.out);
      k <= k + 1;
      if (k == 4) $finish(0);
   endrule
endmodule
