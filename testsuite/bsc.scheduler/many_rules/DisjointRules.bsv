// Three pairs of rules whose predicates are disjoint.
//
// r_zero and r_one test one module parameter for different values and
// share no state instance.  No scheduling step reads the disjointness
// of such a pair, so the scheduler only tests it when asked to
// (-show-rule-rel, or when a .ba file is written).
//
// w_zero and w_one have the same predicates and write one register.
// The Verilog for that register depends on whether the scheduler knows
// the two rules to be exclusive.
//
// m_a and m_b are only asserted to be mutually exclusive, and write one
// register.  Without that verdict the compiler warns that one of them
// shadows the other.

(* synthesize *)
module mkDisjointRules #(parameter Bit#(2) cfg) ();
   Reg#(Bit#(2)) sel <- mkReg(0);
   Reg#(Bit#(8)) a <- mkReg(0);
   Reg#(Bit#(8)) b <- mkReg(0);
   Reg#(Bit#(8)) c <- mkReg(0);
   Reg#(Bit#(8)) d <- mkReg(0);

   rule r_zero (cfg == 0);
      a <= a + 1;
   endrule

   rule r_one (cfg == 1);
      b <= b + 1;
   endrule

   rule w_zero (cfg == 0);
      c <= c + 1;
   endrule

   rule w_one (cfg == 1);
      c <= c + 2;
   endrule

   (* mutually_exclusive = "m_a, m_b" *)
   rule m_a (sel[0] == 1);
      d <= 1;
   endrule

   rule m_b (sel[1] == 1);
      d <= 2;
   endrule
endmodule
