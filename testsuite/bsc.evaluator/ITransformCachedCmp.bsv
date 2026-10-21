// The transform pass keeps, for each and/or/compare definition that it
// shares, the expansion of the definition and the facts that the context
// tests derive from it.  After the definitions it renames the shared
// definitions (the one for "a + b" becomes "sum") and has to make those
// entries again from the renamed definitions.  An entry that still named
// the sum by its old name would not match the same comparison in a rule
// condition, and the selections in the first two rules would stay.
(* synthesize *)
module sysITransformCachedCmp(Empty);
   Reg#(Bit#(8)) a  <- mkReg(0);
   Reg#(Bit#(8)) b  <- mkReg(0);
   Reg#(Bool)    en <- mkReg(False);
   Reg#(Bit#(8)) r1 <- mkReg(0);
   Reg#(Bit#(8)) r2 <- mkReg(0);
   Reg#(Bit#(8)) r3 <- mkReg(0);
   Reg#(Bit#(8)) r4 <- mkReg(0);

   Bit#(8) sum = a + b;

   // A named definition that contains the comparison.  It is still a
   // definition when the pass runs for the second time, so the comparison
   // is entered before the renaming in both runs.
   Bit#(8) val = (sum > 10) ? a : b;

   // The comparison is true in this body, so only "en" is left.
   rule known_true (sum > 10);
      if ((sum > 10) && en) r1 <= 1; else r1 <= 0;
   endrule

   // The comparison is false in this body, so only "en" is left.
   rule known_false (sum <= 10);
      if ((sum > 10) || en) r2 <= 1; else r2 <= 0;
   endrule

   // Nothing is known in this body, so the comparison must stay.
   rule unknown;
      if ((sum > 10) && en) r3 <= 1; else r3 <= 0;
   endrule

   rule use_val;
      r4 <= val;
   endrule
endmodule
