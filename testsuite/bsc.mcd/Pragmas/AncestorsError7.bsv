// This is an error because a clock is given as its own ancestor
(* synthesize
 , clock_ancestors = "c2 AOF c2"
 *)
module sysAncestorsError7(Clock c2, Empty ifc);

  Reg#(Bool) x2 <- mkReg(True, clocked_by c2, reset_by noReset);

  rule r;
    x2 <= !x2;
  endrule

endmodule
