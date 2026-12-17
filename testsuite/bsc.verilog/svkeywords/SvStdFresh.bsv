// The new name of a renamed std package class name (G0132) must not
// clash with a name that the module already uses.
(* synthesize *)
module sysSvStdFresh();
   Reg#(Bit#(8)) process  <- mkReg(0);
   Reg#(Bit#(8)) process_ <- mkReg(1);

   rule step;
      process  <= process + 1;
      process_ <= process_ + process;
   endrule

   rule done (process == 3);
      $display("values %0d %0d", process, process_);
      $finish(0);
   endrule
endmodule
