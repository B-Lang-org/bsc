// Like StateGuard, but what makes the state the same on all paths is known
// only inside the conditional that uses it, and not in the rest of the rule
// condition.  What that branch decides has to reach the shared states.
// Without it, the selection by the wire is left in the condition of rule
// "high", and the rules form an urgency cycle (G0030) that is not in the
// design.

typedef 12 Steps;

function Bit#(n) lastState(Bit#(k) sel, Bit#(n) first, Bit#(n) second);
   Bit#(n) a = first;
   Bit#(n) b = second;
   for (Integer i = 0; i < valueOf(k); i = i + 1) begin
      Bit#(n) c = (sel[i] == 1 ? a : b);
      b = (sel[i] == 1 ? b : a);
      a = c;
   end
   return a;
endfunction

module mkRules#(Reg#(Bit#(8)) x, Wire#(Bit#(Steps)) w, Bool isHigh)(Empty);
   (* descending_urgency = "high, low" *)
   rule high (isHigh);
      x <= x + 1;
   endrule

   rule low;
      x <= x + 2;
      w <= 1;
   endrule
endmodule

// One branch decides
(* synthesize *)
module sysStateBranch(Empty);
   Reg#(Bit#(2)) g <- mkReg(3);
   Reg#(Bit#(8)) x <- mkReg(0);
   Wire#(Bit#(Steps)) w <- mkDWire(0);

   Bit#(4) last = lastState(w, g[0] == 1 ? 3 : 2, g[0] == 1 ? 3 : 12);
   Bit#(4) state = (g[0] == 1 ? last : (g[1] == 1 ? 12 : 3));
   mkRules(x, w, g[1] == 1 && state < 7);
endmodule

// Two nested branches decide together
(* synthesize *)
module sysStateBranches(Empty);
   Reg#(Bit#(2)) g <- mkReg(3);
   Reg#(Bit#(8)) x <- mkReg(0);
   Wire#(Bit#(Steps)) w <- mkDWire(0);

   Bool both = (g[0] == 1 && g[1] == 1);
   Bit#(4) last = lastState(w, both ? 3 : 2, both ? 3 : 12);
   Bit#(4) state = (g[0] == 1 ? (g[1] == 1 ? last : 12) : 12);
   mkRules(x, w, state < 7);
endmodule

// The same for the negation of a one-bit state
(* synthesize *)
module sysStateBranchNot(Empty);
   Reg#(Bit#(5)) g <- mkReg(3);
   Reg#(Bit#(8)) x <- mkReg(0);
   Wire#(Bit#(Steps)) w <- mkDWire(0);

   Bool both = (g[0] == 1 && g[1] == 1);
   Bit#(1) last = lastState(w, both ? g[2] : g[3], both ? g[2] : g[4]);
   Bit#(1) state = (g[0] == 1 ? (g[1] == 1 ? last : 1) : 1);
   mkRules(x, w, state == 0);
endmodule

// The comparison with a constant gives the guard again, as an expression
// that is not in the state
(* synthesize *)
module sysStateGuardAgain(Empty);
   Reg#(Bit#(3)) g <- mkReg(7);
   Reg#(Bit#(8)) x <- mkReg(0);
   Wire#(Bit#(Steps)) w <- mkDWire(0);

   Bool p = (g[0] == 1 ? g[1] == 1 : g[2] == 1);
   Bit#(4) first = (g[0] == 1 ? (g[1] == 1 ? 3 : 12) : (g[2] == 1 ? 3 : 12));
   mkRules(x, w, p && lastState(w, first, 3) < 7);
endmodule

// The same selection twice, so that each path to the first states brings
// other facts about the selection
(* synthesize *)
module sysStateTwice(Empty);
   Reg#(Bit#(2)) g <- mkReg(3);
   Reg#(Bit#(11)) sel <- mkReg(0);
   Reg#(Bit#(8)) x <- mkReg(0);
   Wire#(Bit#(Steps)) w <- mkDWire(0);

   Bit#(4) first  = (g[0] == 1 ? 3 : (w[0] == 1 ? 3 : 12));
   Bit#(4) second = (g[1] == 1 ? 3 : (w[1] == 1 ? 3 : 12));
   Bit#(4) state = lastState(sel, lastState(sel, first, second), 3);
   mkRules(x, w, g[0] == 1 && g[1] == 1 && state == 3);
endmodule
