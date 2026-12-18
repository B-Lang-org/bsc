// With -sva-runtime-checks, a runtime check whose condition depends on the
// result of a system task gets no assertion: that value exists only in
// simulation.  Rule "b" reads "r" only when a bit of the simulation time
// is set, so the check for "r" is such a check.  The check for "u" depends
// on registers only and is asserted.

(* synthesize *)
module sysConflictFreeSVATask();
   Reg#(Bit#(8)) r <- mkReg(0);
   Reg#(Bit#(8)) s <- mkReg(0);
   Reg#(Bit#(8)) u <- mkReg(0);
   Reg#(Bit#(8)) q <- mkReg(0);
   Reg#(Bit#(8)) c <- mkReg(0);

   rule count;
      c <= c + 1;
   endrule

   (* conflict_free = "a, b" *)
   rule a (c[0] == 0);
      r <= s + 1;
      u <= s + 3;
   endrule

   rule b;
      let t <- $stime;
      if (c[1] == 1) s <= s + 2;
      if (t[0] == 1) $display("r = %d", r);
      if (c[2] == 1) q <= u;
   endrule
endmodule
