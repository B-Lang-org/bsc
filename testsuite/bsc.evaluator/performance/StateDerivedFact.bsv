// Like StateGuard, but the condition that is known in the rule body (p) is
// itself a conditional.  The push of "a < 7" makes that conditional again,
// from the first two states.  What is known about it has to reach the
// shared states, although it is not a condition in them.  Without it, the
// rules form an urgency cycle (G0030) that is not in the design.

(* synthesize *)
module sysStateDerivedFact(Empty);
   Reg#(Bit#(3)) g <- mkReg(7);
   Reg#(Bit#(8)) x <- mkReg(0);
   Wire#(Bit#(94)) w <- mkDWire(0);
   Bool p = g[0]==1 ? g[1]==1 : g[2]==1;
   Bit#(4) a = g[0]==1 ? (g[1]==1 ? 3 : 12) : (g[2]==1 ? 3 : 12);
   Bit#(4) b = 3;
   for (Integer i = 0; i < 9; i = i+1) begin
      let c = w[i] == 1 ? a : b;
      b = w[i] == 1 ? b : a;
      a = c;
   end
   for (Integer i=0; i<77; i=i+1)
      a = w[i+9]==1 ? (i%2==0 ? 3 : 4) : a;
   b = 4;
   for (Integer i=0; i<8; i=i+1) begin
      let c = w[i+86] == 1 ? a : b;
      b = w[i+86] == 1 ? b : a;
      a = c;
   end
   (* descending_urgency = "high, low" *)
   rule high (p && a < 7);
      x <= x + 1;
   endrule
   rule low;
      x <= x + 2;
      w <= 1;
   endrule
endmodule
