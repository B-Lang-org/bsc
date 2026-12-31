import Vector::*;

// Three Actions are written into a vector at dynamic indexes and the vector
// is then selected at a dynamic index.  The vector has 4 elements and the
// indexes have 3 bits, so all of them can be out of range.  A register is
// written only when the select index is in range and equal to the index of
// its update, and no later update has the same index.

(* synthesize *)
module sysUpdateSelectActionBounds (Empty);
   Reg#(Bit#(8)) r1 <- mkReg(8'h11);
   Reg#(Bit#(8)) r2 <- mkReg(8'h22);
   Reg#(Bit#(8)) r3 <- mkReg(8'h33);
   Reg#(Bit#(8)) c  <- mkReg(0);

   rule go;
      Bit#(3) u1 = c[2:0];
      Bit#(3) s  = c[5:3];
      // with c[6] set the second update has the index of the first
      Bit#(3) u2 = (c[6] == 1) ? u1 : u1 + 2;
      Bit#(3) u3 = u1 + 5;
      Vector#(4, Action) a = replicate(noAction);
      a[u1] = r1._write(c);
      a[u2] = r2._write(c);
      a[u3] = r3._write(c);
      a[s];
      c <= c + 1;
      $display("%d u=%d,%d,%d s=%d r=%h,%h,%h", c, u1, u2, u3, s, r1, r2, r3);
      if (c == 128) $finish(0);
   endrule
endmodule
