// Rules for the "rule rel" query of Bluetcl

interface RuleRelIfc;
   method Action go(Bool q);
   method Bit#(8) val();
endinterface

(* synthesize *)
module mkRuleRel #(Bool p) (RuleRelIfc);
   Reg#(Bit#(8)) r1 <- mkReg(0);
   Reg#(Bit#(8)) r2 <- mkReg(0);
   Reg#(Bit#(8)) r3 <- mkReg(0);
   Reg#(Bool)    sel <- mkReg(False);

   // disjoint predicates on the module parameter, no common submodule
   rule a (p);
      r1 <= r1 + 1;
   endrule
   rule b (!p);
      r2 <= r2 + 1;
   endrule

   // disjoint predicates on a register, which is a common submodule
   rule c (sel);
      r3 <= r3 + 1;
   endrule
   rule d (!sel);
      r3 <= r3 + 2;
   endrule

   // not disjoint from c or d, and writes the same register
   rule e;
      r3 <= r3 + 3;
   endrule

   // uses no submodule at all
   rule f (p);
      $display("f");
   endrule

   method Action go(Bool q);
      sel <= q;
   endmethod

   method Bit#(8) val() = r1 ^ r2 ^ r3;
endmodule
