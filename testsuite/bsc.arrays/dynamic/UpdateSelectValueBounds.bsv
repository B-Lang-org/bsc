import Vector::*;

// A value is written into a vector at a dynamic index and the vector is
// then selected at a dynamic index.  The vector has 5 elements and the
// indexes have 3 bits, so both can be out of range.  A select out of range
// is unspecified.  When the two indexes are equal the compiler gives the
// value that was written, in range and out of range alike.

(* synthesize *)
module sysUpdateSelectValueBounds (Empty);
   Reg#(Vector#(5, Bit#(8))) rv <- mkReg(unpack(40'hE4D3C2B1A0));
   Reg#(Bit#(8)) c <- mkReg(0);

   rule go;
      Bit#(3) u = c[2:0];
      Bit#(3) s = c[5:3];
      Vector#(5, Bit#(8)) t = rv;
      t[u] = 8'h77;
      c <= c + 1;
      $display("%d u=%d s=%d v=%h", c, u, s, t[s]);
      if (c == 63) $finish(0);
   endrule
endmodule
