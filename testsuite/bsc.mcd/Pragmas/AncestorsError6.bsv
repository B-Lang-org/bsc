// This is an error because the ancestor relationships have a cycle
// (which goes through the default clock)
(* synthesize
 , clock_ancestors = "default_clock AOF c2 AOF default_clock"
 , clock_family = "default_clock, c3"
 *)
module sysAncestorsError6(Clock c2, Clock c3, Empty ifc);

  Reg#(Bool) x1 <- mkReg(False);
  Reg#(Bool) x2 <- mkReg(True, clocked_by c2, reset_by noReset);
  Reg#(Bool) x3 <- mkReg(False, clocked_by c3, reset_by noReset);

  // This is only legal if c2 and c3 are in the family of the default clock
  rule r;
    x1 <= x2;
    x3 <= x1;
  endrule

endmodule
