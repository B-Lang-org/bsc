// When the value of "default_reset" is the name of a Reset argument, the
// attribute designates that argument; it does not name the port of an
// implicit default reset (which was its meaning in earlier releases)

(* synthesize *)
(* default_reset = "rst" *)
module sysDefaultResetNameIsArg(Reset rst, Empty ifc);
   Reg#(UInt#(8)) ctr <- mkReg(0);

   rule r_tick;
      ctr <= ctr + 1;
   endrule
endmodule
