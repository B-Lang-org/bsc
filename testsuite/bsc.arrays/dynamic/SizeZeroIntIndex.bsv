import Vector::*;

// The same as SizeZeroIndex, but the index has type Int#(0)

(* synthesize *)
module sysSizeZeroIntIndex (Empty);
   Reg#(Int#(0)) rg <- mkReg(0);
   Vector#(4, Bit#(8)) ns = genWith(fromInteger);
   Vector#(4, Reg#(Bit#(8))) rs <- genWithM(compose(mkReg, fromInteger));
   Int#(0) zero = 0;

   rule r;
      $display("%d %d %d", ns[zero] + 17, ns[rg] + 42, rs[rg] + 5);
      $finish(0);
   endrule
endmodule
