// Array::zipWith and Array::zipWith3 on fixed-size arrays (no size
// parameter): an element beyond the end of a shorter argument is a
// compile-time error, as it was before the functions got a loop form.
import Array::*;

(* synthesize *)
module sysArrayZipShortBSV();
   Array#(Bit#(8)) a2 = primArrayNew(2, 8'h11);
   Array#(Bit#(8)) a1 = primArrayNew(1, 8'h22);
   function Bit#(8) snd2(Bit#(8) x, Bit#(8) y) = y;
`ifdef ZW3
   function Bit#(8) thd3(Bit#(8) x, Bit#(8) y, Bit#(8) z) = z;
   Array#(Bit#(8)) z = Array::zipWith3(thd3, a2, a2, a1);
`else
   Array#(Bit#(8)) z = Array::zipWith(snd2, a2, a1);
`endif
   rule r;
      $display("len=%0d z1=%h", arrayLength(z), z[1]);
      $finish(0);
   endrule
endmodule
