// Two writes of one register in a rule must have exclusive conditions.
// Here they are exclusive only if the padded value "v" has the same
// don't-care bit in both if-expressions.  Under -split-undetermined-vals,
// each if-expression fills that bit from its own other arm, so the two
// writes are reported as a conflict.  (Without the flag, the same happens
// when "v" is entirely don't-care.)

(* synthesize *)
module sysUndet_FillSharedCall(Empty);
   Reg#(Bit#(2)) e1 <- mkReg(0);
   Reg#(Bit#(2)) e2 <- mkReg(0);
   Reg#(Bool) c1 <- mkReg(False);
   Reg#(Bool) c2 <- mkReg(False);
   Reg#(Bit#(8)) x <- mkReg(0);

   Bit#(2) v = {1'b0, ?};
   Bit#(2) w1 = c1 ? v : e1;
   Bit#(2) w2 = c2 ? v : e2;

   rule r (c1 && c2);
      if (w1 == 2'b01) x <= x + 1;
      if (w2 == 2'b00) x <= x + 16;
   endrule
endmodule
