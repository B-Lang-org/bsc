// Conflicting method calls whose conflict is decided by one condition:
// an unconditional call paired with a conditional one, and two calls under
// the same condition.  The calls under a condition that can be true conflict
// with the unconditional call on the same wire; the calls under a condition
// that cannot be true conflict with nothing.
//
// Each group of rules uses its own wires and conditions, and differs in
// which kind of pair the scheduler meets first.

(* synthesize *)
module sysSingleCondTest();
   Reg#(UInt#(4)) x <- mkReg(0);

   RWire#(Bit#(1)) wa <- mkRWire;
   RWire#(Bit#(1)) wb <- mkRWire;
   RWire#(Bit#(1)) wc1 <- mkRWire;
   RWire#(Bit#(1)) wc2 <- mkRWire;
   RWire#(Bit#(1)) wd <- mkRWire;

   // array elements, and an index that can select off the end of the array
   Bool vals[3];
   for (Integer i = 0; i < 3; i = i + 1) begin
      Reg#(Bool) rg <- mkReg(False);
      vals[i] = rg;
   end
   Reg#(Bit#(2)) idx <- mkReg(0);

   // conditions that can be true
   Bool sA = (x < 3);
   Bool sB = (x < 4);
   Bool sC = (x < 5);
   Bool sD = vals[idx];
   // conditions that cannot be true
   Bool uA = (x < 3) && (x > 5);
   Bool uB = (x < 4) && (x > 6);
   Bool uC = (x < 5) && (x > 7);
   Bool uD = vals[idx] && (x < 6) && (x > 8);

   // Group a: a condition with itself, then the condition with True.

   rule a1_sat;
      if (sA) wa.wset(0);
   endrule

   rule a1_unsat;
      if (uA) wa.wset(0);
   endrule

   rule a2_always;
      wa.wset(1);
   endrule

   // Group b: True with a condition, then the condition with itself.

   rule b1_always;
      wb.wset(1);
   endrule

   rule b2_sat;
      if (sB) wb.wset(0);
   endrule

   rule b2_unsat;
      if (uB) wb.wset(0);
   endrule

   // Group c: a condition with itself on one wire, then True with the
   // condition on another wire.

   rule c1_sat;
      if (sC) wc1.wset(0);
   endrule

   rule c1_unsat;
      if (uC) wc1.wset(0);
   endrule

   rule c2_always;
      wc2.wset(1);
   endrule

   rule c3_sat;
      if (sC) wc2.wset(0);
   endrule

   rule c3_unsat;
      if (uC) wc2.wset(0);
   endrule

   // Group d: as group a, with conditions that select from the array.  The
   // value selected off the end of the array is a don't-care, which the
   // solver may choose freely.

   rule d1_sat;
      if (sD) wd.wset(0);
   endrule

   rule d1_unsat;
      if (uD) wd.wset(0);
   endrule

   rule d2_always;
      wd.wset(1);
   endrule
endmodule
