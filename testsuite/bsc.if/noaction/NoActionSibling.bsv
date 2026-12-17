// The writes to x1 and x2 have the same condition.  It can never be true,
// but one traversal of the expression transformation does not find that
// out, so both rules keep their bodies.
// In rule sibling, the write to w is under if (!p) inside if (p) and becomes
// noAction.  Removing that noAction must not send the write to x1 through
// a second traversal: that one finds its condition False, and rule sibling
// alone is then removed with warning G0023.  The two rules must be treated
// alike.  If the transformation learns to decide this condition in one
// traversal, expect G0023 for both rules here.
(* synthesize *)
module sysNoActionSibling(Empty);
   Reg#(Bool) p <- mkReg(True);
   Reg#(Bit#(8)) a <- mkReg(0);
   Reg#(Bit#(8)) b <- mkReg(0);
   Reg#(Bit#(8)) y <- mkReg(0);
   Reg#(Bit#(8)) w <- mkReg(0);
   Reg#(Bit#(8)) x1 <- mkReg(0);
   Reg#(Bit#(8)) x2 <- mkReg(0);

   Bool e1 = ((a == 1) || (y == 9)) && ((b == 2) || (b == 3));
   Bool e2 = (y == 2) && ((a != 1) || (b == 1));

   rule sibling;
      if (p) begin
         if (!p) w <= 1;
         if (e1 && e2) x1 <= 1;
      end
   endrule

   rule alone;
      if (p) begin
         if (e1 && e2) x2 <= 1;
      end
   endrule
endmodule
