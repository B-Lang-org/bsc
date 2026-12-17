// A product that is wider than 64 bits, with an operand of 8 bits or
// fewer.  Bluesim promotes such an operand to a wide value, and the
// generated C++ for that promotion used to be an ambiguous call.

(* synthesize *)
module sysMulNarrowWide();

   Reg#(UInt#(8))  a8 <- mkReg(200);
   Reg#(UInt#(5))  a5 <- mkReg(29);
   Reg#(Bool)      a1 <- mkReg(True);
   Reg#(UInt#(92)) b  <- mkReg(92'h8000000_00000100_00000003);

   Reg#(Bool) done <- mkReg(False);

   rule test (!done);
      UInt#(100) p8  = unsignedMul(a8, b);
      UInt#(100) q8  = unsignedMul(b, a8);
      UInt#(97)  p5  = unsignedMul(a5, b);
      UInt#(1)   one = unpack(pack(a1));
      UInt#(93)  p1  = unsignedMul(one, b);
      $display("8 * 92  %h", p8);
      $display("92 * 8  %h", q8);
      $display("5 * 92  %h", p5);
      $display("1 * 92  %h", p1);
      done <= True;
   endrule

   rule quit (done);
      $finish(0);
   endrule

endmodule
