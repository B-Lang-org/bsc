// When only the default reset of the top-level module is designated, the
// implicit default clock remains and Bluesim drives it under the name
// that it gets from "clock_prefix"

(* synthesize *)
(* default_reset = "rst_in", clock_prefix = "MYCLK" *)
module sysDefaultResetArgTopPrefix(Reset rst_in, Empty ifc);
   Reg#(UInt#(8)) ctr <- mkReg(0);

   rule r_tick;
      ctr <= ctr + 1;
      $display("tick %0d", ctr);
      if (ctr == 3) $finish(0);
   endrule
endmodule
