// Both arms of the if-else read r, under different conditions: the then-arm
// when d, the else-arm always.  So "reader" reads r when (c && d) || !c, and
// must conflict with "writer" (r.read SB r.write, but out.read SB out.write).

(* synthesize *)
module sysUseCondIfDiffCond();

   Reg#(UInt#(4)) cycle <- mkReg(0);
   Reg#(Bool) c <- mkReg(False);
   Reg#(Bool) d <- mkReg(False);
   Reg#(Bit#(8)) r <- mkReg(10);
   Reg#(Bit#(8)) out <- mkReg(0);
   Reg#(Bit#(8)) seen <- mkReg(0);
   Reg#(Bool) wFired <- mkReg(False);
   Reg#(Bool) rFired <- mkReg(False);

   rule count;
      cycle <= cycle + 1;
   endrule

   rule writer (cycle == 1 && !d);
      r <= 42;
      wFired <= True;
      seen <= out;
   endrule

   rule reader (cycle == 1);
      rFired <= True;
      out <= c ? (d ? r : 0) : (r + 1);
   endrule

   rule check (cycle == 2);
      // In bsc's order (writer, reader), reader reads what writer stored.
      if (wFired && rFired)
         if (out != 43)
            $display("UNSOUND: reader computed %0d from the old r", out);
         else
            $display("writer and reader fired together");
      else
         $display("writer fired: %b, reader fired: %b (not together; conflict respected)",
                  wFired, rFired);
      $finish(0);
   endrule

endmodule
