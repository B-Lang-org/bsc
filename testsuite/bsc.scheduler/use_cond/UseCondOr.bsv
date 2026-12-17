// The predicate of "reader" is true when x == 1 || y == 1.  When x and y are
// both 1, each operand decides the result on its own, but the rule still
// depends on at least one of them, so it must conflict with "writer", which
// clears both (x.read and y.read SB the writes, but out.read SB out.write).

(* synthesize *)
module sysUseCondOr();

   Reg#(UInt#(4)) cycle <- mkReg(0);
   Reg#(Bit#(8)) x <- mkReg(1);
   Reg#(Bit#(8)) y <- mkReg(1);
   Reg#(Bit#(8)) out <- mkReg(0);
   Reg#(Bit#(8)) seen <- mkReg(0);
   Reg#(Bool) wFired <- mkReg(False);
   Reg#(Bool) rFired <- mkReg(False);

   rule count;
      cycle <= cycle + 1;
   endrule

   rule writer (cycle == 1 && x == 1 && y == 1);
      x <= 0;
      y <= 0;
      wFired <= True;
      seen <= out;
   endrule

   rule reader (cycle == 1 && (x == 1 || y == 1));
      rFired <= True;
      out <= 7;
   endrule

   rule check (cycle == 2);
      // In bsc's order (writer, reader), the predicate of reader is false
      // once writer has fired.
      if (wFired && rFired)
         $display("UNSOUND: reader fired after writer cleared x and y");
      else
         $display("writer fired: %b, reader fired: %b (not together; conflict respected)",
                  wFired, rFired);
      $finish(0);
   endrule

endmodule
