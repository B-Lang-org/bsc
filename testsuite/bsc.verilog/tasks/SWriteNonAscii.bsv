// Characters with the top bit set, in a destination of each size.
// Bluesim sign-extended such a character over the characters before
// it when the destination was 9 to 64 bits wide.
(* synthesize *)
module sysSWriteNonAscii();

   rule r;
      Bit#(8)  a <- $swriteAV("%c", 8'hC3);
      Bit#(16) b <- $swriteAV("%c%c", 8'h41, 8'hC3);
      Bit#(32) c <- $swriteAV("%c%c%c%c", 8'h41, 8'h80, 8'hFF, 8'h42);
      Bit#(64) d <- $swriteAV("%c%c%c%c%c%c%c%c",
                              8'h41, 8'h80, 8'h42, 8'hFF,
                              8'h43, 8'hC3, 8'h44, 8'hA9);
      Bit#(72) e <- $swriteAV("%c%c%c%c%c%c%c%c%c",
                              8'h41, 8'h80, 8'h42, 8'hFF,
                              8'h43, 8'hC3, 8'h44, 8'hA9, 8'h45);
      $display("%h", a);
      $display("%h", b);
      $display("%h", c);
      $display("%h", d);
      $display("%h", e);
      $finish;
   endrule

endmodule
