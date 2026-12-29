// Multiply, divide, modulo and shifts by a count of symbolic width.
// Each value is the same as that of a copy of mkMulDiv that is specialized
// for the width.

interface IfcMD#(numeric type w);
   method Bit#(w) mul(Bit#(w) a, Bit#(w) b);
   method Bit#(w) quo(Bit#(w) a, Bit#(w) b);
   method Bit#(w) rem(Bit#(w) a, Bit#(w) b);
   method Bit#(w) shl(Bit#(w) a, Bit#(w) n);
   method Bit#(w) shr(Bit#(w) a, Bit#(w) n);
   method Int#(w) sar(Int#(w) a, Bit#(w) n);
   method Int#(w) smul(Int#(w) a, Int#(w) b);
endinterface

(* synthesize *)
module mkMulDiv(IfcMD#(w));
   method mul(a, b) = a * b;
   method quo(a, b) = a / b;
   method rem(a, b) = a % b;
   method shl(a, n) = a << n;
   method shr(a, n) = a >> n;
   method sar(a, n) = a >> n;
   method smul(a, b) = a * b;
endmodule

(* synthesize *)
module sysMulDivBSV(Empty);
   IfcMD#(1)  u1  <- mkMulDiv;
   IfcMD#(8)  u8  <- mkMulDiv;
   IfcMD#(33) u33 <- mkMulDiv;
   IfcMD#(70) u70 <- mkMulDiv;
   Reg#(Bit#(3))  c  <- mkReg(0);
   Reg#(Bit#(70)) pa <- mkReg(70'h2A_5A5A_F00D_1234_BEEF);
   Reg#(Bit#(70)) pb <- mkReg(70'h01_0000_0003_0007_0011);
   rule r;
      c <= c + 1;
      pa <= (pa << 7) ^ (pa >> 3) ^ 70'h15;
      pb <= (pb << 3) ^ (pb >> 5);
      Bit#(70) a = pa;
      Bit#(70) b = pb | 1;
      Bit#(70) n = zeroExtend(c);
      $display("c=%0d", c);
      $display(" mul  %h %h %h %h", u1.mul(truncate(a), truncate(b)), u8.mul(truncate(a), truncate(b)),
               u33.mul(truncate(a), truncate(b)), u70.mul(a, b));
      $display(" quo  %h %h %h %h", u1.quo(truncate(a), truncate(b)), u8.quo(truncate(a), truncate(b)),
               u33.quo(truncate(a), truncate(b)), u70.quo(a, b));
      $display(" rem  %h %h %h %h", u1.rem(truncate(a), truncate(b)), u8.rem(truncate(a), truncate(b)),
               u33.rem(truncate(a), truncate(b)), u70.rem(a, b));
      $display(" shl  %h %h %h %h", u1.shl(truncate(a), truncate(n)), u8.shl(truncate(a), truncate(n)),
               u33.shl(truncate(a), truncate(n)), u70.shl(a, n));
      $display(" shr  %h %h %h %h", u1.shr(truncate(a), truncate(n)), u8.shr(truncate(a), truncate(n)),
               u33.shr(truncate(a), truncate(n)), u70.shr(a, n));
      $display(" sar  %h %h %h %h", u1.sar(unpack(truncate(a)), truncate(n)), u8.sar(unpack(truncate(a)), truncate(n)),
               u33.sar(unpack(truncate(a)), truncate(n)), u70.sar(unpack(a), n));
      $display(" smul %h %h %h %h", u1.smul(unpack(truncate(a)), unpack(truncate(b))), u8.smul(unpack(truncate(a)), unpack(truncate(b))),
               u33.smul(unpack(truncate(a)), unpack(truncate(b))), u70.smul(unpack(a), unpack(b)));
      if (c == 5) $finish(0);
   endrule
endmodule
