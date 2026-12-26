import ProbeWire::*;

// The id method of mkProbeWire conflicts with itself, so it has no port
// limit: every use goes to one port and the schedule keeps the callers
// apart.  For a value method that is not enough.  The port mux selects
// an argument by the rule that uses it, not by the condition of the use,
// and a use in a rule predicate or in an instantiation is not muxed.
// Each module here has two uses that the schedule does not keep apart,
// so each is a resource error (G0002), as it is for a one-port method.

// Two rules that both fire; the conditions of their uses are exclusive.
// (The Verilog used to give y the argument of r2's use.)
module sysResourceSelfConflictTwoRules (Empty);
   ProbeWire#(Bit#(8)) pw <- mkProbeWire;
   Reg#(Bool) c <- mkReg(False);
   Reg#(Bit#(8)) y <- mkReg(0);
   Reg#(Bit#(8)) z <- mkReg(0);

   rule r1;
      if (c) y <= pw.id(11);
   endrule

   rule r2;
      if (!c) z <= pw.id(22);
   endrule

   rule step;
      c <= !c;
   endrule
endmodule

// One rule with two uses under exclusive conditions.
// (The Verilog used to give both uses the first argument.)
module sysResourceSelfConflictOneRule (Empty);
   ProbeWire#(Bit#(8)) pw <- mkProbeWire;
   Reg#(Bool) c <- mkReg(False);
   Reg#(Bit#(8)) y <- mkReg(0);

   rule r;
      y <= c ? pw.id(11) : pw.id(22);
      c <= !c;
   endrule
endmodule

// A use in a rule predicate and a use in another rule's body.
// (This used to end in an internal error in mkSel.)
module sysResourceSelfConflictPredicate (Empty);
   ProbeWire#(Bit#(8)) pw <- mkProbeWire;
   Reg#(Bit#(8)) k <- mkReg(3);
   Reg#(Bit#(8)) y <- mkReg(0);
   Reg#(Bit#(8)) z <- mkReg(7);

   rule r (pw.id(k) == 3);
      k <= k + 1;
   endrule

   rule s;
      y <= pw.id(z);
   endrule
endmodule

// A use in an instantiation and a use in a rule body.
// (This used to end in an internal error in mkSel.)
module sysResourceSelfConflictInstance (Empty);
   ProbeWire#(Bit#(8)) pw <- mkProbeWire;
   Reg#(Bit#(8)) k <- mkReg(3);
   Reg#(Bit#(8)) y <- mkReg(0);
   Reg#(Bit#(8)) z <- mkReg(7);

   mkResourceSelfConflict_Sub( pw.id(k) );

   rule s;
      y <= pw.id(z);
   endrule
endmodule

// make a module with an instantiation argument which is dynamic
(* synthesize *)
module mkResourceSelfConflict_Sub#(Bit#(8) b) ();
   rule r;
      $display(b);
   endrule
endmodule

interface ResourceSelfConflictGet;
   method Bit#(8) get(Bit#(8) x);
endinterface

// A value method and a rule that does not conflict with it, because the
// conditions of their uses are exclusive.
// (This used to end in an internal error in mlookup.)
module sysResourceSelfConflictMethod (ResourceSelfConflictGet);
   ProbeWire#(Bit#(8)) pw <- mkProbeWire;
   Reg#(Bool) flag <- mkReg(False);
   Reg#(Bit#(8)) y <- mkReg(0);
   Reg#(Bit#(8)) k <- mkReg(5);

   rule r (!flag);
      y <= pw.id(k);
   endrule

   rule t;
      flag <= !flag;
   endrule

   method Bit#(8) get(Bit#(8) x) = flag ? pw.id(x) : 0;
endmodule

interface ResourceSelfConflictLook;
   method Bit#(8) look(Bit#(8) x);
endinterface

// An imported value method that is declared SBR with itself has no port
// limit either, and the schedule lets its callers fire together.
import "BVI" ResourceSelfConflictLook =
module vMkResourceSelfConflictLook (ResourceSelfConflictLook);
   default_clock clk(CLK);
   default_reset no_reset;
   method D_OUT look(ADDR);
   schedule look SBR look;
endmodule

// Two rules that both fire.
// (The Verilog used to give both rules the result for r2's argument.)
module sysResourceSelfConflictSBRTwoRules (Empty);
   ResourceSelfConflictLook c <- vMkResourceSelfConflictLook;
   Reg#(Bit#(8)) y <- mkReg(0);
   Reg#(Bit#(8)) z <- mkReg(0);

   rule r1;
      y <= c.look(1);
   endrule

   rule r2;
      z <= c.look(2);
   endrule
endmodule

// A value method and a rule.
// (This used to end in an internal error in mlookup.)
module sysResourceSelfConflictSBRMethod (ResourceSelfConflictGet);
   ResourceSelfConflictLook c <- vMkResourceSelfConflictLook;
   Reg#(Bit#(8)) y <- mkReg(0);
   Reg#(Bit#(8)) k <- mkReg(5);

   rule r;
      y <= c.look(k);
   endrule

   method Bit#(8) get(Bit#(8) x) = c.look(x);
endmodule
