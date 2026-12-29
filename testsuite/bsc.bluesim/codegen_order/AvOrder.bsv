interface SrcIfc;
   method ActionValue#(Bit#(8)) get;
endinterface

(* synthesize *)
module mkAvSrc (SrcIfc);
   Reg#(Bit#(8)) r <- mkReg(0);

   method ActionValue#(Bit#(8)) get;
      r <= r + 1;
      return r;
   endmethod
endmodule

// One rule which uses the values of two ActionValue methods.  With
// "onlyB", the value of the first is not used.
module mkAvCore #(Bool onlyB) (Empty);
   SrcIfc s1 <- mkAvSrc;
   SrcIfc s2 <- mkAvSrc;
   Reg#(Bit#(8)) x <- mkReg(0);
   Reg#(Bit#(8)) y <- mkReg(0);
   Reg#(Bit#(8)) z <- mkReg(0);
   Reg#(Bit#(8)) w <- mkReg(0);

   rule go;
      let a <- s1.get;
      let b <- s2.get;
      Bit#(8) fa = (a * 3) + 1;
      Bit#(8) fb = (b * 5) + 2;
      if (onlyB) begin
         y <= fb;
         w <= fb ^ 8'h55;
      end
      else begin
         x <= fa;
         z <= fa ^ 8'h0F;
         y <= fb;
         w <= fb ^ 8'h55;
      end
   endrule
endmodule

(* synthesize *)
module mkAvBoth (Empty);
   let c <- mkAvCore(False);
endmodule

(* synthesize *)
module mkAvOnlyB (Empty);
   let c <- mkAvCore(True);
endmodule

// A design in which mkAvOnlyB comes before mkAvBoth
(* synthesize *)
module sysAvOrder (Empty);
   Empty x <- mkAvOnlyB;
   Empty m <- mkAvBoth;

   Reg#(Bit#(8)) n <- mkReg(0);

   rule fin;
      n <= n + 1;
      if (n == 10) $finish(0);
   endrule
endmodule
