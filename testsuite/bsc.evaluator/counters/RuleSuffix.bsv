package RuleSuffix;

// Without the rule-name check the evaluator gives the rules of a module a
// running suffix.  Each synthesized module is elaborated by its own run of
// the evaluator, so both modules below number their rules from zero.

(* synthesize *)
module sysRuleSuffixA(Empty);
   Reg#(UInt#(8)) count <- mkReg(0);
   for (Integer i = 0; i < 3; i = i + 1)
      rule tick (count == fromInteger(i));
         count <= count + 1;
      endrule
   Rules high = rules
      rule tick (count == 3);
         count <= 4;
      endrule
   endrules;
   Rules wrap = rules
      rule tick (count == 4);
         count <= 0;
      endrule
   endrules;
   addRules(rJoin(high, wrap));
endmodule

(* synthesize *)
module sysRuleSuffixB(Empty);
   Reg#(UInt#(8)) count <- mkReg(0);
   for (Integer i = 0; i < 3; i = i + 1)
      rule tick (count == fromInteger(i));
         count <= count + 1;
      endrule
   Rules high = rules
      rule tick (count == 3);
         count <= 4;
      endrule
   endrules;
   Rules wrap = rules
      rule tick (count == 4);
         count <= 0;
      endrule
   endrules;
   addRules(rJoin(high, wrap));
endmodule

endpackage
