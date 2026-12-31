// Each step selects between two states by a bit of the wire, so there are
// 4096 paths from the last state to the first ones.  The guard of rule
// "high" gives all of them the same result, so the rule does not depend on
// the wire.  Rule "low" sets the wire and is less urgent than "high".  When
// the comparison is pushed into the shared states without use of the guard,
// the selection by the wire is left in the condition of "high", and the
// rules form an urgency cycle (G0030) that is not in the design.

typedef 12 Steps;

function Bit#(4) lastState(Bit#(Steps) sel, Bit#(4) first, Bit#(4) second);
   Bit#(4) a = first;
   Bit#(4) b = second;
   for (Integer i = 0; i < valueOf(Steps); i = i + 1) begin
      Bit#(4) c = (sel[i] == 1 ? a : b);
      b = (sel[i] == 1 ? b : a);
      a = c;
   end
   return a;
endfunction

(* synthesize *)
module sysStateGuard(Empty);
   Reg#(Bit#(2)) g <- mkReg(3);
   Reg#(Bit#(2)) d <- mkReg(1);
   Reg#(Bit#(8)) x <- mkReg(0);
   Wire#(Bit#(Steps)) w <- mkDWire(0);

   Bit#(4) v0 = (g[0] == 1 ? 3 : (d[0] == 1 ? 2 : 12));
   Bit#(4) v1 = (g[1] == 1 ? 3 : (d[1] == 1 ? 2 : 12));
   Bit#(4) state = lastState(w, v0, v1);

   (* descending_urgency = "high, low" *)
   rule high (g[0] == 1 && g[1] == 1 && state == 3);
      x <= x + 1;
   endrule

   rule low;
      x <= x + 2;
      w <= 1;
   endrule
endmodule
