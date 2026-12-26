// Division where one operand is wider than 64 bits and the other is
// not, in the argument of a submodule instantiation.  A division there
// has no name of its own: the generated C++ has it inside the
// constructor argument, as an expression.  That is a different path in
// Bluesim from the same division in a rule, for the two cases with a
// wide result as much as for the two with a narrow one.
//
// Bluesim only, like DivMixedWidth and DivideByZeroMixedWidth.

interface DivMixedInstArgVals;
   method Bit#(100) wq;
   method Bit#(100) wr;
   method Bit#(32)  nq;
   method Bit#(32)  nr;
endinterface

(* synthesize *)
module mkDivMixedInstArgMid #(parameter Bit#(100) w, parameter Bit#(32) n)
                             (DivMixedInstArgVals);

   // wide / narrow and narrow % wide have a wide result
   Reg#(Bit#(100)) rwq <- mkReg(primQuot(w, n));
   Reg#(Bit#(100)) rwr <- mkReg(primRem(n, w));

   // narrow / wide and wide % narrow have a narrow result
   Reg#(Bit#(32))  rnq <- mkReg(primQuot(n, w));
   Reg#(Bit#(32))  rnr <- mkReg(primRem(w, n));

   method wq = rwq;
   method wr = rwr;
   method nq = rnq;
   method nr = rnr;
endmodule

(* synthesize *)
module sysDivMixedInstArg();

   // a wide value that is above and one that is below the narrow one,
   // then each operand zero
   DivMixedInstArgVals above <- mkDivMixedInstArgMid(633825300114114700748351615033, 1000003);
   DivMixedInstArgVals below <- mkDivMixedInstArgMid(12345, 4000000000);
   DivMixedInstArgVals zeron <- mkDivMixedInstArgMid(633825300114114700748351615033, 0);
   DivMixedInstArgVals zerow <- mkDivMixedInstArgMid(0, 4000000000);

   Reg#(Bool) done <- mkReg(False);

   rule show (!done);
      $display("above wq=%h wr=%h nq=%h nr=%h", above.wq, above.wr, above.nq, above.nr);
      $display("below wq=%h wr=%h nq=%h nr=%h", below.wq, below.wr, below.nq, below.nr);
      $display("zeron wq=%h wr=%h nq=%h nr=%h", zeron.wq, zeron.wr, zeron.nq, zeron.nr);
      $display("zerow wq=%h wr=%h nq=%h nr=%h", zerow.wq, zerow.wr, zerow.nq, zerow.nr);
      done <= True;
   endrule

   rule quit (done);
      $finish(0);
   endrule

endmodule
