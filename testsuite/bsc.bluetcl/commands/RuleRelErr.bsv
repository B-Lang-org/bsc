// A module whose scheduling fails in resource allocation (G0002), after
// the first rule relationships have been computed.  The .ba file with
// the partial scheduling information still answers "rule rel".

interface RuleRelLut;
   method Bit#(8) lookup(Bit#(8) x);
endinterface

(* synthesize *)
module mkRuleRelLut(RuleRelLut);
   method Bit#(8) lookup(Bit#(8) x) = x + 1;
endmodule

(* synthesize *)
module mkRuleRelErr #(Bool p) ();
   RuleRelLut lut <- mkRuleRelLut;
   Reg#(Bit#(8)) r1 <- mkReg(0);
   Reg#(Bit#(8)) r2 <- mkReg(0);
   Reg#(Bit#(8)) r3 <- mkReg(0);
   Reg#(Bit#(8)) r4 <- mkReg(0);
   Reg#(Bool)    sel <- mkReg(False);

   // no common submodule
   rule a (p);
      r1 <= r1 + 1;
   endrule
   rule b (!p);
      r2 <= r2 + 1;
   endrule

   // disjoint predicates on a register, and both write r1
   rule c (sel);
      r1 <= r1 + 2;
   endrule
   rule d (!sel);
      r1 <= r1 + 3;
   endrule

   // two calls of a one-port value method with different arguments
   rule u1;
      r3 <= lut.lookup(r3);
   endrule
   rule u2;
      r4 <= lut.lookup(r4 + 1);
   endrule
endmodule
