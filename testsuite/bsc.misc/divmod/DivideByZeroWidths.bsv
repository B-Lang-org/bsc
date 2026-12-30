// Check that a runtime divide-by-zero yields an all-ones quotient and
// a remainder equal to the dividend at every width, on both the narrow
// (<= 64 bit) and wide (> 64 bit) Bluesim paths.
// The widths 65, 70 and 100 are deliberately not multiples of the
// 32-bit word size, to exercise the masking of the top partial word.
//
// A 1-bit operand that is the result of a comparison is inlined, and
// reaches the generated C++ as a bool.
//
// The signed operators divide the magnitudes and restore the sign, so
// a negative dividend gives a quotient of +1 where a non-negative one
// gives all ones, and a signed remainder is again the dividend.
//
// Bluesim only: the Verilog backend produces x for all of these.

module sysDivideByZeroWidths();

// The divisors live in registers so that they are not constant-folded,
// which would turn these into elaboration-time errors instead.
Reg#(UInt#(1))   z1   <- mkReg(0);
Reg#(UInt#(8))   z8   <- mkReg(0);
Reg#(UInt#(16))  z16  <- mkReg(0);
Reg#(UInt#(32))  z32  <- mkReg(0);
Reg#(UInt#(40))  z40  <- mkReg(0);
Reg#(UInt#(64))  z64  <- mkReg(0);
Reg#(UInt#(65))  z65  <- mkReg(0);
Reg#(UInt#(70))  z70  <- mkReg(0);
Reg#(UInt#(100)) z100 <- mkReg(0);
Reg#(UInt#(128)) z128 <- mkReg(0);
Reg#(Int#(16))   zs16 <- mkReg(0);

// Non-zero divisors, to confirm ordinary division still works.
Reg#(UInt#(32))  d32  <- mkReg(7);
Reg#(UInt#(100)) d100 <- mkReg(7);

Reg#(Bool) done <- mkReg(False);

rule test (!done);
  // Each comparison is used once, so that it is inlined into the
  // division: a bool dividend, and a bool divisor that is zero.
  UInt#(1) is7 = unpack(pack(d32 == 7));
  UInt#(1) is8 = unpack(pack(d32 == 8));
  $display("q1    %h", is7 / z1);
  $display("r1    %h", z1 % is8);
  // A wider dividend over a bool divisor that is zero.  The remainder
  // is the dividend's low bit, which is 0 for an even dividend.
  $display("r8/1  %h", primRem(8'd200, pack(d32 == 9)));
  $display("q8    %h", UInt#(8)'(200)     / z8);
  $display("r8    %h", UInt#(8)'(200)     % z8);
  $display("q16   %h", UInt#(16)'(1203)   / z16);
  $display("r16   %h", UInt#(16)'(1203)   % z16);
  $display("q32   %h", UInt#(32)'(123456) / z32);
  $display("r32   %h", UInt#(32)'(123456) % z32);
  $display("q40   %h", UInt#(40)'(123456) / z40);
  $display("r40   %h", UInt#(40)'(123456) % z40);
  $display("q64   %h", UInt#(64)'(999999) / z64);
  $display("r64   %h", UInt#(64)'(999999) % z64);
  $display("q65   %h", UInt#(65)'(12345)  / z65);
  $display("r65   %h", UInt#(65)'(12345)  % z65);
  $display("q70   %h", UInt#(70)'(12345)  / z70);
  $display("r70   %h", UInt#(70)'(12345)  % z70);
  $display("q100  %h", UInt#(100)'(12345) / z100);
  $display("r100  %h", UInt#(100)'(12345) % z100);
  $display("q128  %h", UInt#(128)'(12345) / z128);
  $display("r128  %h", UInt#(128)'(12345) % z128);
  $display("sq16+ %h", Int#(16)'(1203)    / zs16);
  $display("sr16+ %h", Int#(16)'(1203)    % zs16);
  $display("sq16- %h", Int#(16)'(-1203)   / zs16);
  $display("sr16- %h", Int#(16)'(-1203)   % zs16);
  $display("ok32  %d %d", UInt#(32)'(123456) / d32, UInt#(32)'(123456) % d32);
  $display("ok100 %d %d", UInt#(100)'(12345) / d100, UInt#(100)'(12345) % d100);
  done <= True;
endrule

rule quit (done);
  $finish(0);
endrule

endmodule
