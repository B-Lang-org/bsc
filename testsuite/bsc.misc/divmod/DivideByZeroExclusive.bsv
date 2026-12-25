// The compiler decides whether the conditions of two rules can be true
// together by asking an SMT solver, and the solver has its own
// definition of a division by zero: the quotient is all ones and the
// remainder is the dividend.  With that definition the two rules of
// each pair below are mutually exclusive, so they are scheduled without
// a conflict check between them.  If Bluesim computed a different
// value, both rules of a pair would fire in the same cycle.
//
// Bluesim only: the Verilog backend produces x for these divisions.

module sysDivideByZeroExclusive();

Reg#(UInt#(8)) x  <- mkReg(7);
Reg#(UInt#(8)) y  <- mkReg(0);

Reg#(UInt#(8)) cq <- mkReg(0);
Reg#(UInt#(8)) cr <- mkReg(0);
Reg#(UInt#(8)) n  <- mkReg(0);

// With y == 0 the quotient is 255, so only q2 fires.
rule q1 (x / y != 255);
  cq <= cq + 1;
endrule

rule q2 (y == 0);
  cq <= cq + 2;
endrule

// With y == 0 the remainder is x, so only r2 fires.
rule r1 (x % y != x);
  cr <= cr + 1;
endrule

rule r2 (y == 0);
  cr <= cr + 2;
endrule

rule tick;
  $display("cq=%d cr=%d", cq, cr);
  n <= n + 1;
  if (n == 3) $finish(0);
endrule

endmodule
