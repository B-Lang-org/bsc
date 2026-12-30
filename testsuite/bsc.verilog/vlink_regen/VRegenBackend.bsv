// A module whose elaboration depends on the back end: the two back
// ends' .ba files of it describe different designs

(* synthesize *)
module sysVRegenBackend(Empty);
`ifdef __GENVERILOG__
   Reg#(Bit#(8)) rg <- mkReg(1);
`else
   Reg#(Bit#(8)) rg <- mkReg(0);
`endif
   rule done;
      $display("rg = %0d", rg);
      $finish(0);
   endrule
endmodule
