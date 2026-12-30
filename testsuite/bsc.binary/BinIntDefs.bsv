package BinIntDefs;

// Constants for BinInt.bsv.  A .bo or .ba file stores an integer as
// base-254 digits.  The reader adds up the digits in an Int while the
// value fits and in an Integer after that, so the table has values on
// both sides of that switch, with both signs.

Integer intVals[27] = {
   0,                                        // zero
   1,
   253,                                      // the largest digit
   254,                                      // two digits
   255,
   9223372036854775679,                      // the largest value read in Int with a 64-bit Int
   9223372036854775680,                      // the smallest value that switches to Integer
   9223372036854775807,                      // 2^63 - 1
   9223372036854775808,                      // 2^63
   9223372036854775933,
   18446744073709551615,                     // 2^64 - 1
   18446744073709551616,                     // 2^64
   2342736497361113022719,                   // the largest Int accumulator, then one more digit
   340282366920938463463374607431768211457,  // 2^128 + 1
   -1,
   -253,
   -254,
   -255,
   -9223372036854775679,
   -9223372036854775680,
   -9223372036854775807,
   -9223372036854775808,
   -9223372036854775933,
   -18446744073709551615,
   -18446744073709551616,
   -2342736497361113022719,
   -340282366920938463463374607431768211457
};

// A Real is stored as an Integer mantissa and an Int exponent
Real realVals[4] = { 0.001, -0.375, 1.0e300, -1.0e-300 };

endpackage
