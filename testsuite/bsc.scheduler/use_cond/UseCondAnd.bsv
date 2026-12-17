// "reader" computes x == 1 && y == 1 in its body.  When x and y are both 0,
// each operand decides the result on its own, but the rule still depends on
// at least one of them, so it must conflict with "writer", which sets both
// (x.read and y.read SB the writes, but out.read SB out.write).

(* synthesize *)
module sysUseCondAnd();

   Reg#(UInt#(4)) cycle <- mkReg(0);
   Reg#(Bit#(8)) x <- mkReg(0);
   Reg#(Bit#(8)) y <- mkReg(0);
   Reg#(Bool) out <- mkReg(False);
   Reg#(Bool) seen <- mkReg(False);
   Reg#(Bool) wFired <- mkReg(False);
   Reg#(Bool) rFired <- mkReg(False);

   rule count;
      cycle <= cycle + 1;
   endrule

   rule writer (cycle == 1 && x != 1 && y != 1);
      x <= 1;
      y <= 1;
      wFired <= True;
      seen <= out;
   endrule

   rule reader (cycle == 1);
      rFired <= True;
      out <= (x == 1 && y == 1);
   endrule

   rule check (cycle == 2);
      // In bsc's order (writer, reader), reader reads what writer stored.
      if (wFired && rFired)
         if (!out)
            $display("UNSOUND: reader computed False from the old x and y");
         else
            $display("writer and reader fired together");
      else
         $display("writer fired: %b, reader fired: %b (not together; conflict respected)",
                  wFired, rFired);
      $finish(0);
   endrule

endmodule
