// Rules related by each kind of scheduling attribute, by a conflict
// cycle, by system tasks, by an interface method, and by a submodule
// which has a rule between two of its methods.
//
// A rule name inside an attribute is a separate occurrence of the name,
// with its own source position, from the one at the rule's definition.
// The expected output locks the schedule and the compiler's messages,
// which report a rule at its definition (the dynamic scheduling warning
// is at the definition of cf_r2), for both ways of enumerating rule pairs.

interface AttrSub;
   method Action m1();
   method Action m2();
endinterface

// Execution order: m1, sub_rule, m2
(* synthesize *)
module mkAttrRules_Sub(AttrSub);
   Reg#(int) rg1 <- mkRegU;
   Reg#(int) rg2 <- mkRegU;
   Reg#(int) rg3 <- mkRegU;

   rule sub_rule;
      rg2 <= rg1;
   endrule

   method Action m1();
      rg3 <= rg2;
   endmethod

   method Action m2();
      rg1 <= 17;
   endmethod
endmodule

interface AttrRules;
   method Action put(Bit#(8) v);
   method Bit#(8) get();
endinterface

(* synthesize *)
module mkAttrRules(AttrRules);
   AttrSub s <- mkAttrRules_Sub;
   Reg#(Bool) p1 <- mkReg(True);
   Reg#(Bool) p2 <- mkReg(False);
   Reg#(int) rg1 <- mkRegU;
   Reg#(int) rg2 <- mkRegU;
   Reg#(int) rg3 <- mkRegU;

   Reg#(Bit#(2)) sel <- mkReg(0);
   Reg#(Bit#(8)) x <- mkReg(0);
   Reg#(Bit#(8)) y <- mkReg(0);
   Reg#(Bit#(8)) z <- mkReg(0);
   Reg#(Bit#(8)) w <- mkReg(0);
   Reg#(Bit#(8)) c1 <- mkReg(0);
   Reg#(Bit#(8)) c2 <- mkReg(0);
   Reg#(Bit#(8)) c3 <- mkReg(0);

   // conflict_free rules whose methods have a rule between them, in the
   // opposite order from the one which cf_middle imposes
   (* conflict_free = "cf_r1, cf_r2" *)
   rule cf_r1;
      if (p1)
         s.m1();
      rg1 <= 17;
   endrule

   rule cf_r2;
      if (p2)
         s.m2();
      rg3 <= rg2;
   endrule

   rule cf_middle;
      rg2 <= rg1;
   endrule

   // three conflicting rules, with a user urgency order; they also
   // conflict with the method put
   (* descending_urgency = "du_c, du_a, du_b" *)
   rule du_a (sel != 0);
      x <= x + 1;
   endrule

   rule du_b;
      x <= x + 2;
   endrule

   rule du_c (sel == 3);
      x <= x + 3;
   endrule

   // rules which do not conflict, until one preempts the other
   (* preempts = "pre_a, pre_b" *)
   rule pre_a (sel == 2);
      y <= y + 1;
   endrule

   rule pre_b;
      z <= z + 1;
   endrule

   // rules which both call system tasks, with a user execution order
   (* execution_order = "eo_b, eo_a" *)
   rule eo_a;
      $display("a %d", y);
   endrule

   rule eo_b;
      $display("b %d", z);
   endrule

   // writers of one register, asserted never to be enabled together
   (* mutually_exclusive = "me_a, me_b" *)
   rule me_a (sel[0] == 1);
      w <= 1;
   endrule

   rule me_b (sel[1] == 1);
      w <= 2;
   endrule

   // three rules whose execution order is a cycle, which the compiler
   // breaks by making two of them conflict
   rule cyc_a (sel == 1);
      c2 <= c1;
   endrule

   rule cyc_b;
      c3 <= c2;
   endrule

   rule cyc_c;
      c1 <= c3;
   endrule

   method Action put(Bit#(8) v);
      x <= x + v;
   endmethod

   method Bit#(8) get();
      return w;
   endmethod
endmodule
