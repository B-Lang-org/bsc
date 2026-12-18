// The elaboration of this module depends on the backend through the
// preprocessor only, so its .ba carries no backend mark
(* synthesize *)
module sysCrossElabMacro();
`ifdef __GENVERILOG__
   Reg#(Bit#(8)) rg <- mkReg(1);
`else
   Reg#(Bit#(8)) rg <- mkReg(0);
`endif
   rule r;
      $display("val %0d", rg);
      $finish(0);
   endrule
endmodule
