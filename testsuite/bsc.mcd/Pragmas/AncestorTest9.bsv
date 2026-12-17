// The ancestor relationships can branch (c1 is an ancestor of both c2 and
// c3) and join again (c4 has both c2 and c3 as ancestors); that is not a
// cycle
(* synthesize *)
(* clock_ancestors = "c1 AOF c2 AOF c4, c1 AOF c3 AOF c4" *)
module sysAncestorTest9(Clock c1, Clock c2, Clock c3, Clock c4, Empty ifc);

  Reg#(Bool) x1 <- mkReg(False, clocked_by c1, reset_by noReset);
  Reg#(Bool) x2 <- mkReg(False, clocked_by c2, reset_by noReset);
  Reg#(Bool) x3 <- mkReg(False, clocked_by c3, reset_by noReset);
  Reg#(Bool) x4 <- mkReg(False, clocked_by c4, reset_by noReset);

  // This is only legal if the four clocks are in the same family
  rule r;
    x1 <= x2;
    x3 <= x4;
  endrule

endmodule
