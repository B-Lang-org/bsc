// Error: the port of the designated default reset is named both with
// "default_reset_port" and with "reset" on the argument

(* synthesize *)
(* default_reset = "rst_in", default_reset_port = "XRST" *)
module sysDefaultResetArg_PortTwice((* reset = "YRST" *) Reset rst_in, Empty ifc);
   Reg#(UInt#(8)) ctr <- mkReg(0);

   rule r_tick;
      ctr <= ctr + 1;
   endrule
endmodule
