import BRAMCore::*;

(* synthesize *)
module sysBRAMWideBELoad();
   BRAM_PORT_BE#(Bit#(1), Bit#(520), 65) hexRam <-
      mkBRAMCore1BELoad(2, False, "bram_wide_be.hex", False);
   BRAM_PORT_BE#(Bit#(1), Bit#(520), 65) binRam <-
      mkBRAMCore1BELoad(2, False, "bram_wide_be.bits", True);

   Reg#(Bit#(2)) step <- mkReg(0);

   rule checkLoads;
      step <= step + 1;
      if (step < 2) begin
         hexRam.put(0, truncate(step), 0);
         binRam.put(0, truncate(step), 0);
      end
      if (step != 0) begin
         Bit#(520) expectedHex = step == 1 ? {8'ha5, 480'b0, 32'h123456e7}
                                           : 520'hfedcba18;
         Bit#(520) expectedBin = step == 1 ? {8'h96, 480'b0, 32'h98765419}
                                           : 520'h103254e6;
         if (hexRam.read != expectedHex || binRam.read != expectedBin) begin
            $display("Loaded word %0d differs: hex=%h bin=%h",
                     step - 1, hexRam.read, binRam.read);
            $finish(1);
         end
         else if (step == 2) begin
            $display("Loaded both words from both files");
            $finish(0);
         end
      end
   endrule
endmodule
