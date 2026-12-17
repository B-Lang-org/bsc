// This is an error because the ancestor relationships have a cycle:
// c2 would be an ancestor of c3 and c3 would be an ancestor of c2
(* synthesize
 , clock_ancestors = "c2 AOF c3, c3 AOF c2"
 *)
module sysAncestorsError5(Clock c2, Clock c3, Empty ifc);

  Reg#(Bool) x2 <- mkReg(True, clocked_by c2, reset_by noReset);
  Reg#(Bool) x3 <- mkReg(False, clocked_by c3, reset_by noReset);

  // This is only legal if c2 and c3 are in the same family
  rule r;
    x2 <= x3;
  endrule

endmodule
