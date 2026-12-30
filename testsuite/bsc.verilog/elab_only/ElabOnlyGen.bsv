// A module whose elaboration depends on the back end: the reset value
// is 7 for Verilog and 3 for Bluesim

(* synthesize *)
module sysEGen(Empty);
   Reg#(Bit#(8)) rg <- mkReg(genVerilog ? 7 : 3);
   rule done;
      $display("rg = %0d", rg);
      $finish(0);
   endrule
endmodule
