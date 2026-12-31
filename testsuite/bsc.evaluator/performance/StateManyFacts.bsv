// Like StateGuard, but the paths to the first states differ in many facts
// that can matter there: the 7 bits that "relevant" uses are also selected
// on in the last steps.  What the rule condition decides (g) has to
// reach the first states on all of these paths.  Without it, the rules form
// an urgency cycle (G0030) that is not in the design.

(* synthesize *)
module sysStateManyFacts(Empty);
   Reg#(Bool) g <- mkReg(True);
   Reg#(Bit#(8)) x <- mkReg(0);
   Wire#(Bit#(120)) w <- mkDWire(0);
   Bool relevant = False;
   for (Integer i=0; i<7; i=i+1)
      relevant = relevant || w[i+113]==1;
   Bit#(4) a = g ? 3 : (relevant ? 2 : 12);
   Bit#(4) b = g ? 3 : 12;
   for (Integer i = 0; i < 9; i = i+1) begin
      let c = w[i] == 1 ? a : b;
      b = w[i] == 1 ? b : a;
      a = c;
   end
   for (Integer i=0; i<103; i=i+1)
      a = w[i+9]==1 ? (i%2==0 ? 3 : 4) : a;
   b = 4;
   for (Integer i=0; i<8; i=i+1) begin
      let c = w[i+112] == 1 ? a : b;
      b = w[i+112] == 1 ? b : a;
      a = c;
   end
   (* descending_urgency = "high, low" *)
   rule high (g && a < 7);
      x <= x + 1;
   endrule
   rule low;
      x <= x + 2;
      w <= 1;
   endrule
endmodule
