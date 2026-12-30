// Tests the Boolean simplification of the expression transformation in
// cases where one operand of && or ||, or an enclosing condition, decides
// another operand.  The registers step through all values of p, q and r,
// and x through 0 to 7.  opt.exp checks the simulation output, the
// reduced expressions in the generated Verilog and, for the merged
// writes, the output of the lift stage.
//
// Each operand of && is first transformed assuming the other, and each
// operand of || assuming the negation of the other, so in a written &&
// or || a decided operand is a constant by the time the two are
// combined.  The guards that relate two operands that are not constants
// (one implies, excludes or covers the other) are tested where the && or
// || is built from an "if" or a case: the if-and- and if-or- lines of
// rule show, and the merged writes of rules fsm and implied.

typedef enum {S0, S1, S2, S3, S4} State deriving (Eq, Bits);

(* synthesize *)
module sysBoolGuards(Empty);
   Reg#(Bit#(4)) count <- mkReg(0);
   Reg#(Bool) p <- mkReg(False);
   Reg#(Bool) q <- mkReg(False);
   Reg#(Bool) r <- mkReg(False);
   Reg#(Bit#(3)) x <- mkReg(0);
   Reg#(State) state <- mkReg(S0);
   Reg#(Bool) orFlag <- mkReg(False);
   Reg#(Bool) andFlag <- mkReg(True);
   Reg#(Bool) andImp <- mkReg(False);
   Reg#(Bool) andExc <- mkReg(False);
   Reg#(Bool) andExc2 <- mkReg(False);
   Reg#(Bool) orImp <- mkReg(False);
   Reg#(Bool) orCov <- mkReg(False);
   Reg#(Bool) orCov2 <- mkReg(False);

   Bool pq = p && q;
   Bool pr = p || r;
   Bool x3 = x == 3;
   Bool x4 = x == 4;
   Bool nx3 = !x3;
   Bool nx4 = !x4;
   Bool x3q = x3 && q;
   Bool nx3q = nx3 || q;

   rule step;
      p <= count[0] == 0;
      q <= count[1] == 0;
      r <= count[2] == 0;
      x <= truncate(count);
      count <= count + 1;
   endrule

   // The writes of one register in the arms of a case merge into one
   // write.  Its value is built from the arm conditions with the same ||
   // and && rules, and here neither operand is a constant: orFlag gets
   // "state == S1 || state != S2" and andFlag "state != S1 && state == S2".
   rule fsm;
      case (state)
         S0: begin state <= S1; orFlag <= True;  andFlag <= False; end
         S1: begin state <= S2; orFlag <= True;  andFlag <= False; end
         S2: begin state <= S3; orFlag <= False; andFlag <= True;  end
         S3: begin state <= S4; end
         S4: begin state <= S0; orFlag <= True;  andFlag <= False; end
      endcase
   endrule

   // The same for the two branches of an if.  The value written in one
   // branch is used more than once, so it is a shared definition, which
   // the transformation of that branch leaves as it is: the merged write
   // is the && or || of the condition and that value.  andExc and andExc2
   // have the same operands in the two orders, and so have orCov and
   // orCov2.
   rule implied;
      if (x3) andImp <= nx4; else andImp <= False;      // x3 && nx4
      if (x3q) andExc <= x4; else andExc <= False;      // x3q && x4
      if (x4) andExc2 <= x3q; else andExc2 <= False;    // x4 && x3q
      if (x3) orImp <= True; else orImp <= x3q;         // x3 || x3q
      if (nx3q) orCov <= True; else orCov <= x3;        // nx3q || x3
      if (x3) orCov2 <= True; else orCov2 <= nx3q;      // x3 || nx3q
   endrule

   rule show (count != 0);
      // &&: one operand implies the other, so the result is the stronger one
      $display("and-implies   %b %b", pq && pr, pr && pq);
      // &&: one operand implies the negation of the other, so False
      $display("and-excludes  %b %b", pq && !p, !p && pq);
      // ||: one operand implies the other, so the result is the weaker one
      $display("or-implies    %b %b", pq || pr, pr || pq);
      // ||: the negation of one operand implies the other, so True
      $display("or-covers     %b %b", pr || !p, !p || pr);
      // unrelated operands reach the last guard and stay as they are
      $display("unrelated     %b %b", q && r, q || r);
      // the same rules on comparisons with a constant and their negations
      $display("eq-implies    %b %b", x3 && !x4, !x4 && x3);
      $display("eq-excludes   %b %b %b %b", x3 && x4, x4 && x3, x3 && !x3, !x3 && x3);
      $display("ne-implies    %b %b", x3 || !x4, !x4 || x3);
      $display("ne-covers     %b %b %b %b", !x3 || !x4, !x4 || !x3, x3 || !x3, !x3 || x3);
      // a condition decides a nested test of itself, in either branch
      $display("if-decided    %d %d", p ? (p ? 2'd1 : 2'd2) : 2'd3, q ? 2'd3 : (q ? 2'd1 : 2'd2));
      $display("not-decided   %b %b", p ? !p : q, p ? q : !p);
      // an if whose condition decides one branch is the && or || of the
      // condition and the other branch, which is a shared definition
      $display("if-and-imp    %b %b", x3 ? nx4 : (x3 && r), nx3 ? x4 : (nx3 && r));
      $display("if-and-exc    %b %b", x3 ? x4 : (x3 && p), nx3 ? x3q : (nx3 && p));
      $display("if-or-imp     %b %b", x3 ? (x3 || r) : x3q, x3 ? (x3 || p) : nx4);
      $display("if-or-cov     %b %b", nx3 ? (nx3 || r) : nx4, x3 ? (x3 || q) : nx3q);
      $display("merged-writes %b %b", orFlag, andFlag);
      $display("merged-ifs    %b %b %b %b %b %b", andImp, andExc, andExc2, orImp, orCov, orCov2);
      if (count == 9) $finish(0);
   endrule
endmodule
