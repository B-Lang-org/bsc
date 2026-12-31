// Two rules write one register under conditions that compare it with the size.
interface ShowRulesIfc#(numeric type w);
   method Bit#(w) val;
endinterface

(* synthesize *)
module mkShowRules(ShowRulesIfc#(w));
   Reg#(Bit#(w)) rg <- mkReg(0);
   rule up (rg != fromInteger(valueOf(w)));
      rg <= rg + 1;
   endrule
   rule wrap (rg == fromInteger(valueOf(w)));
      rg <= 0;
   endrule
   method val = rg;
endmodule

(* synthesize *)
module sysSpecShowRulesBSV(Empty);
   ShowRulesIfc#(5) u <- mkShowRules;
   Reg#(Bit#(5)) n <- mkReg(0);
   rule count;
      n <= n + 1;
      if (n == 20) $finish(0);
   endrule
endmodule
