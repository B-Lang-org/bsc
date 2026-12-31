// A register with an unspecified reset value.  With -opt-undetermined-vals
// the value is chosen at the link, from -unspecified-to.
(* synthesize *)
module sysUnspecRelink();
   Reg#(Bit#(8)) r <- mkReg(?);
   rule show;
      $display("%h", r);
      $finish(0);
   endrule
endmodule
