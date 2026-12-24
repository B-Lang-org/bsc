// Destinations whose width is not a multiple of 8, of each size.  The
// string fills the destination, so the bits of the first character
// that do not fit are dropped.  Bluesim left them set, above the
// width of the value, so a comparison with the expected value failed.
(* synthesize *)
module sysSWriteOddWidth();

   rule r;
      Bit#(4)  a <- $swriteAV("a");
      Bit#(12) b <- $swriteAV("ab");
      Bit#(36) c <- $swriteAV("abcde");
      Bit#(68) d <- $swriteAV("abcdefghi");
      $display("%h %b", a, a == 4'h1);
      $display("%h %b", b, b == 12'h162);
      $display("%h %b", c, c == 36'h162636465);
      $display("%h %b", d, d == 68'h16263646566676869);
      $finish;
   endrule

endmodule
