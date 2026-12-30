// Sign extension and signed right shifts of 70-bit values.  Each result is
// printed and compared with the value that it must have, including after
// 96-bit temporaries have populated the 3-word buffer freelist with 1s.
(* synthesize *)
module sysWideSignExt(Empty);
   Reg#(Bit#(96)) fill <- mkReg('1);
   Reg#(Int#(40)) s <- mkReg(-2);
   Reg#(Int#(70)) x <- mkReg(unpack(70'h2A_5A5A_F00D_1234_BEEF));
   Reg#(Bit#(7)) n <- mkReg(0);
   rule r;
      // Populate the 3-word WideData freelist with all-ones upper bits
      Bit#(96) dirty = (fill >> n) | '1;
      fill <= dirty;
      Bit#(70) ones = '1;
      // sign extension
      Int#(70) e = signExtend(s);
      // shift by a count that is not constant (0, 1, and >= width)
      Int#(70) y = x >> n;
      Bit#(70) want = (n == 0) ? 70'h2A_5A5A_F00D_1234_BEEF :
                      (n == 1) ? 70'h35_2D2D_7806_891A_5F77 : ones;
      // shift by a constant count, below and above the width
      Int#(70) c = x >> 4;
      Int#(70) f = x >> 100;
      $display("ext   %h %b", pack(e), pack(e) == (ones - 1));
      $display("count %h %b", pack(y), pack(y) == want);
      $display("const %h %b", pack(c), pack(c) == 70'h3E_A5A5_AF00_D123_4BEE);
      $display("over  %h %b", pack(f), pack(f) == ones);
      n <= (n == 0) ? 1 : 80;
      if (n == 80) $finish(0);
   endrule
endmodule
