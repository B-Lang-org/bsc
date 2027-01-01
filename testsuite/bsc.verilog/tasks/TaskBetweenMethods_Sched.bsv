// The exported relations between a method m1 that executes a task and later
// methods that execute a value-returning task (see tasks.exp).  m1 is SBR
// with a later method only if the result of the task can get out of that
// method in the same cycle.

import "BDPI" function ActionValue#(Bit#(32)) tbm_value (Bit#(32) x);
import "BDPI" function ActionValue#(Bit#(0))  tbm_note (Bit#(32) x);
import "BDPI" function Bit#(32) tbm_func (Bit#(32) x);

interface PassIfc;
   method Action put(Bit#(32) x);
   method Bit#(32) get();
endinterface

// a combinational path from the argument of put to the result of get
(* synthesize *)
module mkTaskBetweenMethods_PassWire (PassIfc);
   Wire#(Bit#(32)) w <- mkDWire(0);
   method Action put(Bit#(32) x);
      w <= x;
   endmethod
   method Bit#(32) get() = w;
endmodule

// no such path
(* synthesize *)
module mkTaskBetweenMethods_PassReg (PassIfc);
   Reg#(Bit#(32)) r <- mkReg(0);
   method Action put(Bit#(32) x);
      r <= x;
   endmethod
   method Bit#(32) get() = r;
endmodule

interface EscapeIfc;
   method Action m1(Bit#(32) x);
   method ActionValue#(Bit#(32)) ret();
   method ActionValue#(Bit#(32)) retExpr(Bit#(32) y);
   method Action toWire();
   method Action toCond();
   method Action toChain(Bit#(32) y);
   method Action toSub();
   method Action toPulse();
   (* always_enabled *)
   method Action toBypass();
   method Action imported();
   method Bit#(32) get();
endinterface

// The result of the task of each method after m1 can get out.
(* synthesize *)
module mkTaskBetweenMethods_Escape (EscapeIfc);
   Wire#(Bit#(32)) w1 <- mkDWire(0);
   Wire#(Bit#(32)) w2 <- mkDWire(0);
   Wire#(Bit#(32)) w3 <- mkDWire(0);
   Wire#(Bit#(32)) w4 <- mkDWire(0);
   Wire#(Bit#(32)) w5 <- mkBypassWire;
   PulseWire pw <- mkPulseWire;
   PassIfc p <- mkTaskBetweenMethods_PassWire;

   // (the argument in the condition makes m1 conflict with itself, so that
   // the relations checked for m1 do not include the one with itself)
   method Action m1(Bit#(32) x);
      if (x != 0) $display("m1 x=%0d", x);
   endmethod

   // the result is the return value
   method ActionValue#(Bit#(32)) ret();
      let t <- $stime();
      return t;
   endmethod

   // the result is part of the return value
   method ActionValue#(Bit#(32)) retExpr(Bit#(32) y);
      let t <- $stime();
      return (t + y);
   endmethod

   // the result is the argument of a wire write
   method Action toWire();
      let t <- $stime();
      w1 <= t;
   endmethod

   // the result is in the condition of a wire write
   method Action toCond();
      let t <- $stime();
      if (t[4] == 1) w2 <= 7;
   endmethod

   // the result reaches a wire through local definitions
   method Action toChain(Bit#(32) y);
      let t <- $stime();
      let u = t + y;
      let v = (u << 2) ^ y;
      w3 <= v;
   endmethod

   // the result is the argument of a submodule method with a path
   method Action toSub();
      let t <- $stime();
      p.put(t);
   endmethod

   // the result is in the condition of a call without an argument (the
   // path of the submodule starts at the enable)
   method Action toPulse();
      let t <- $stime();
      if (t[4] == 1) pw.send;
   endmethod

   // the result is the argument of a call without an enable (the path of
   // the submodule starts at the argument)
   method Action toBypass();
      let t <- $stime();
      w5 <= t;
   endmethod

   // the result of an imported ActionValue function
   method Action imported();
      let t <- tbm_value(0);
      w4 <= t;
   endmethod

   method Bit#(32) get() = w1 ^ w2 ^ w3 ^ w4 ^ w5 ^ p.get ^ (pw ? 1 : 0);
endmodule

interface NoEscapeIfc;
   method Action m1(Bit#(32) x);
   method Action toReg();
   method ActionValue#(Bit#(32)) retOld();
   method Action toPrint();
   method Action toTimeArg(Bit#(32) x);
   method Action unused();
   method ActionValue#(Bit#(0)) zeroWidth();
   method Action toSub();
   method Bit#(32) get();
endinterface

// The result of the task of no method after m1 can get out in the same
// cycle.
(* synthesize *)
module mkTaskBetweenMethods_NoEscape (NoEscapeIfc);
   Reg#(Bit#(32)) r1 <- mkReg(0);
   Reg#(Bit#(32)) r2 <- mkReg(0);
   Reg#(Bit#(32)) r3 <- mkReg(0);
   PassIfc p <- mkTaskBetweenMethods_PassReg;

   // (the argument in the condition makes m1 conflict with itself, so that
   // the relations checked for m1 do not include the one with itself)
   method Action m1(Bit#(32) x);
      if (x != 0) $display("m1 x=%0d", x);
   endmethod

   // the result is only stored in a register
   method Action toReg();
      let t <- $stime();
      r1 <= t;
   endmethod

   // the result is stored, and the old value of the register is returned
   method ActionValue#(Bit#(32)) retOld();
      let t <- $stime();
      r2 <= t;
      return r2;
   endmethod

   // the result is printed and stored
   method Action toPrint();
      let t <- $stime();
      $display("t=%0d", t);
      if (t[4] == 1) r3 <= t;
   endmethod

   // the result is only an argument of another task
   method Action toTimeArg(Bit#(32) x);
      $display("%0t: x=%0d", $time, x);
   endmethod

   // the result is not used
   method Action unused();
      let t <- $stime();
   endmethod

   // the result has no bits
   method ActionValue#(Bit#(0)) zeroWidth();
      let z <- tbm_note(7);
      return z;
   endmethod

   // the result is the argument of a submodule method without a path
   method Action toSub();
      let t <- $stime();
      p.put(t);
   endmethod

   method Bit#(32) get() = r1 ^ r2 ^ r3 ^ p.get;
endmodule

interface RuleIfc;
   method Action   rput(Bit#(32) x);
   method Bit#(32) rget();
endinterface

// Rule r1 calls a foreign function in an expression, which is not a task:
// no order with the task of rule r2.
(* synthesize *)
module mkTaskBetweenMethods_FunCall (RuleIfc);
   Wire#(Bit#(32)) w1 <- mkDWire(0);
   Wire#(Bit#(32)) w2 <- mkDWire(0);
   Reg#(Bit#(32)) acc <- mkReg(0);

   rule r1;
      acc <= tbm_func(w1);
   endrule

   rule r2;
      let t <- $stime();
      w2 <= t;
   endrule

   method Action rput(Bit#(32) x);
      w1 <= x;
   endmethod

   method Bit#(32) rget() = w2;
endmodule

interface TwoRulesIfc;
   method Action   tput(Bit#(32) x);
   method Bit#(32) tget();
endinterface

// The order of the tasks of rule r1 and rule r2 puts tput before tget.
(* synthesize *)
module mkTaskBetweenMethods_TwoRules (TwoRulesIfc);
   Wire#(Bit#(32)) w1 <- mkDWire(0);
   Wire#(Bit#(32)) w2 <- mkDWire(0);

   rule r1;
      $display("r1 w1=%0d", w1);
   endrule

   rule r2;
      let t <- $stime();
      w2 <= t;
   endrule

   method Action tput(Bit#(32) x);
      w1 <= x;
   endmethod

   method Bit#(32) tget() = w2;
endmodule

interface ClockIfc;
   method Action ca(Bit#(32) x);
   method ActionValue#(Bit#(32)) cb();
endinterface

// The two methods are in different clock domains: their tasks are not in
// one block.
(* synthesize *)
module mkTaskBetweenMethods_TwoClocks #(Clock c2, Reset r2) (ClockIfc);
   Reg#(Bit#(32)) a <- mkReg(0);
   Reg#(Bit#(32)) b <- mkReg(0, clocked_by c2, reset_by r2);

   method Action ca(Bit#(32) x);
      $display("ca x=%0d", x);
      a <= x;
   endmethod

   method ActionValue#(Bit#(32)) cb();
      let t <- $stime();
      b <= t;
      return t;
   endmethod
endmodule
