// Division where the two operands have different widths.
//
// BSC does not require the operands of a division to be the same width,
// and the result is typed to just one of them:
//   primQuot :: Bit k -> Bit n -> Bit k   (result = dividend width)
//   primRem  :: Bit k -> Bit n -> Bit n   (result = divisor  width)
// These are reachable from the exported Prelude functions unsignedQuot
// and signedQuot as well as from primQuot/primRem directly.
//
// Bluesim used to get all of the mixed cases wrong:
//   - a wide operand with a narrow one failed to compile at all, both
//     when the result was narrow (no matching C++ operator) and when it
//     was wide (no wop_quot/wop_rem taking a plain integer);
//   - two wide operands with the dividend wider than the divisor hung
//     forever, because wide_quot_rem forms (divisor << shift) and the
//     shift preserves the divisor's width, silently truncating it.
//
// The divisors live in registers so nothing is constant-folded.
//
// Bluesim only: iverilog cannot do wide division (see divmod.exp).

module sysDivMixedWidth();

// narrow / narrow, mismatched widths
Reg#(Bit#(64))  a1 <- mkReg(1234567890123456789);
Reg#(Bit#(8))   b1 <- mkReg(7);

// wide / wide, equal widths
Reg#(Bit#(96))  a2 <- mkReg(39614081257132168796771975173);
Reg#(Bit#(96))  b2 <- mkReg(1099511627779);

// wide / narrow
Reg#(Bit#(100)) a3 <- mkReg(633825300114114700748351615033);
Reg#(Bit#(32))  b3 <- mkReg(1000003);

// narrow / wide
Reg#(Bit#(32))  a4 <- mkReg(4000000000);
Reg#(Bit#(100)) b4 <- mkReg(1180591620717411303431);

// wide / wide, divisor wider than dividend
Reg#(Bit#(100)) a5 <- mkReg(633825300114114700748351615033);
Reg#(Bit#(128)) b5 <- mkReg(1267650600228229401496703205383);

// wide / wide, dividend wider than divisor -- this one used to hang
Reg#(Bit#(128)) a6 <- mkReg(170141183460469231731687303715884105727);
Reg#(Bit#(100)) b6 <- mkReg(1180591620717411303431);

// narrow / narrow, dividend narrower than divisor
Reg#(Bit#(8))   a7 <- mkReg(8'hc8);
Reg#(Bit#(64))  b7 <- mkReg(64'h3);

// narrow / wide, where the quotient is not zero
Reg#(Bit#(32))  a8 <- mkReg(32'hee6b2800);
Reg#(Bit#(100)) b8 <- mkReg(100'h3039);
Reg#(Bit#(64))  a9 <- mkReg(64'hfedcba9876543210);
Reg#(Bit#(100)) b9 <- mkReg(100'h1234567);

// wide / narrow, where the remainder needs more than 32 bits
Reg#(Bit#(100)) a10 <- mkReg(100'h8000000000000000000003039);
Reg#(Bit#(64))  b10 <- mkReg(64'hf000000000000001);

// wide / narrow, where the narrow operand is 8 bits or 1 bit
Reg#(Bit#(100)) a11 <- mkReg(100'h8000000000000000000003039);
Reg#(Bit#(8))   b11 <- mkReg(8'hfb);
Reg#(Bit#(100)) a12 <- mkReg(100'h8000000000000000000003039);
Reg#(Bit#(1))   b12 <- mkReg(1'h1);
Reg#(Bit#(1))   a13 <- mkReg(1'h1);
Reg#(Bit#(100)) b13 <- mkReg(100'h3);

// wide / wide with different numbers of words, the top bit of the
// dividend set, and a remainder that is not zero
Reg#(Bit#(65))  a14 <- mkReg(65'h10000000000003039);
Reg#(Bit#(129)) b14 <- mkReg(129'h10000000007);
Reg#(Bit#(129)) a15 <- mkReg(129'h100000000000000400000000000000063);
Reg#(Bit#(65))  b15 <- mkReg(65'h10000000000000003);

// a dividend whose top word is partly used, below a wider divisor
Reg#(Bit#(70))  a16 <- mkReg(70'h20000000000000004d);
Reg#(Bit#(128)) b16 <- mkReg(128'h200000001);

Reg#(Bool) done <- mkReg(False);

rule test (!done);
  $display("64/8    q=%h r=%h", primQuot(a1, b1), primRem(a1, b1));
  $display("96/96   q=%h r=%h", primQuot(a2, b2), primRem(a2, b2));
  $display("100/32  q=%h r=%h", primQuot(a3, b3), primRem(a3, b3));
  $display("32/100  q=%h r=%h", primQuot(a4, b4), primRem(a4, b4));
  $display("100/128 q=%h r=%h", primQuot(a5, b5), primRem(a5, b5));
  $display("128/100 q=%h r=%h", primQuot(a6, b6), primRem(a6, b6));
  $display("8/64    q=%h r=%h", primQuot(a7, b7), primRem(a7, b7));
  $display("32/100b q=%h r=%h", primQuot(a8, b8), primRem(a8, b8));
  $display("64/100  q=%h r=%h", primQuot(a9, b9), primRem(a9, b9));
  $display("100/64  q=%h r=%h", primQuot(a10, b10), primRem(a10, b10));
  $display("100/8   q=%h r=%h", primQuot(a11, b11), primRem(a11, b11));
  $display("100/1   q=%h r=%h", primQuot(a12, b12), primRem(a12, b12));
  $display("1/100   q=%h r=%h", primQuot(a13, b13), primRem(a13, b13));
  $display("65/129  q=%h r=%h", primQuot(a14, b14), primRem(a14, b14));
  $display("129/65  q=%h r=%h", primQuot(a15, b15), primRem(a15, b15));
  $display("70/128  q=%h r=%h", primQuot(a16, b16), primRem(a16, b16));
  done <= True;
endrule

rule quit (done);
  $finish(0);
endrule

endmodule
