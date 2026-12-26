// Each line shows expressions that the expression transformation reduces
// with one rule of its &&, ||, if or ! simplification: one operand, or the
// enclosing condition, decides the other operand.  The operands differ
// from rule to rule and both operand orders are present, so a rule that
// tests or returns the wrong operand changes a line.  The registers step
// through all values of p, q and r, and x through 0 to 7.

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

   Bool pq = p && q;
   Bool pr = p || r;
   Bool x3 = x == 3;
   Bool x4 = x == 4;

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
      $display("merged-writes %b %b", orFlag, andFlag);
      if (count == 9) $finish(0);
   endrule
endmodule
