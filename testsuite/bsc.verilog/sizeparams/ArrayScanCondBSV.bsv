// Fixed-size arrays (no size parameter): Array::scanl on an array that a
// dynamic condition chooses from two lengths, and zipWithAny of Vectors of
// different fixed lengths, whose result has the length of its type.
import Array::*;
import Vector::*;

(* synthesize *)
module sysArrayScanCondBSV();
   Reg#(Bool) c <- mkReg(False);
   function Bit#(8) add8(Bit#(8) a, Bit#(8) b) = a + b;
   Array#(Bit#(8)) a2 = primArrayNew(2, 8'h01);
   Array#(Bit#(8)) a3 = primArrayNew(3, 8'h02);
   Array#(Bit#(8)) a = c ? a2 : a3;
   Array#(Bit#(8)) s = Array::scanl(add8, 8'h10, a);
   Vector#(4, Bit#(8)) v4 = genWith(fromInteger);
   Vector#(2, Bit#(8)) w2 = replicate(8'h10);
   Vector#(2, Bit#(8)) zl = zipWithAny(add8, v4, w2);
   Vector#(2, Bit#(8)) zs = zipWithAny(add8, w2, v4);
   rule r;
      $display("c=%b s1=%h s2=%h", c, s[1], s[2]);
      $display("zipLong=%h foldLong=%h zipShort=%h foldShort=%h",
               pack(zl), Vector::foldl(add8, 0, zl), pack(zs), Vector::foldl(add8, 0, zs));
      c <= !c;
      if (c) $finish(0);
   endrule
endmodule
