// The inline pass inlines a definition that is used once and keeps a
// definition that is used more than once.

(* synthesize *)
module sysInlineUses();
   Reg#(Bit#(16)) src <- mkRegU;
   Reg#(Bit#(16)) twice <- mkRegU;
   Reg#(Bit#(16)) once <- mkRegU;

   // (src + 7) is one value with two uses, both in this product.
   rule useTwice;
      twice <= (src + 7) * (src + 7);
   endrule

   // (src + 9) has one use.
   rule useOnce;
      once <= (src + 9) * 3;
   endrule
endmodule
