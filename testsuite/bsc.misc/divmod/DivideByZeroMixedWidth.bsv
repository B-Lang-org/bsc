// Divide-by-zero where the two operands have different widths.
//
// The quotient is typed to the dividend and the remainder to the
// divisor, so the two results can have different widths.  The quotient
// must be all ones at the dividend's width.  The remainder must be the
// dividend at the divisor's width: truncated when the divisor is the
// narrower operand, zero-extended when it is the wider one.  Neither
// is at the width the division was computed in.
//
// This is the point where the divide-by-zero rule and the mixed-width
// promotion interact: a narrow operand is promoted and the division runs
// at the wider width, so both results have to survive being truncated
// back down.
//
// Bluesim only: the Verilog backend produces x for all of these.

module sysDivideByZeroMixedWidth();

Reg#(Bit#(64))  a1 <- mkReg(1234567890123456789);
Reg#(Bit#(8))   z1 <- mkReg(0);

Reg#(Bit#(100)) a2 <- mkReg(633825300114114700748351615033);
Reg#(Bit#(32))  z2 <- mkReg(0);

Reg#(Bit#(32))  a3 <- mkReg(4000000000);
Reg#(Bit#(100)) z3 <- mkReg(0);

Reg#(Bit#(128)) a4 <- mkReg(170141183460469231731687303715884105727);
Reg#(Bit#(100)) z4 <- mkReg(0);

Reg#(Bit#(100)) a5 <- mkReg(633825300114114700748351615033);
Reg#(Bit#(128)) z5 <- mkReg(0);

// narrow / narrow, dividend narrower than divisor
Reg#(Bit#(8))   a6 <- mkReg(8'hc8);
Reg#(Bit#(64))  z6 <- mkReg(0);

// a 64-bit operand, which fills its C type, beside a wide one
Reg#(Bit#(64))  a7 <- mkReg(64'hfedcba9876543210);
Reg#(Bit#(100)) z7 <- mkReg(0);
Reg#(Bit#(100)) a8 <- mkReg(100'h8000000000000000000003039);
Reg#(Bit#(64))  z8 <- mkReg(0);

// wide / wide with different numbers of words
Reg#(Bit#(65))  a9 <- mkReg(65'h10000000000003039);
Reg#(Bit#(129)) z9 <- mkReg(0);
Reg#(Bit#(129)) a10 <- mkReg(129'h100000000000000400000000000000063);
Reg#(Bit#(65))  z10 <- mkReg(0);

// a 1-bit divisor that is a comparison, which is a bool in C++, under
// an even dividend
Reg#(Bit#(100)) a11 <- mkReg(100'h8000000000000000000003038);
Reg#(Bit#(32))  d11 <- mkReg(7);

Reg#(Bool) done <- mkReg(False);

rule test (!done);
  $display("64/8    q=%h r=%h", primQuot(a1, z1), primRem(a1, z1));
  $display("100/32  q=%h r=%h", primQuot(a2, z2), primRem(a2, z2));
  $display("32/100  q=%h r=%h", primQuot(a3, z3), primRem(a3, z3));
  $display("128/100 q=%h r=%h", primQuot(a4, z4), primRem(a4, z4));
  $display("100/128 q=%h r=%h", primQuot(a5, z5), primRem(a5, z5));
  $display("8/64    q=%h r=%h", primQuot(a6, z6), primRem(a6, z6));
  $display("64/100  q=%h r=%h", primQuot(a7, z7), primRem(a7, z7));
  $display("100/64  q=%h r=%h", primQuot(a8, z8), primRem(a8, z8));
  $display("65/129  q=%h r=%h", primQuot(a9, z9), primRem(a9, z9));
  $display("129/65  q=%h r=%h", primQuot(a10, z10), primRem(a10, z10));
  $display("100/1   q=%h r=%h", primQuot(a11, pack(d11 == 8)), primRem(a11, pack(d11 == 9)));
  done <= True;
endrule

rule quit (done);
  $finish(0);
endrule

endmodule
