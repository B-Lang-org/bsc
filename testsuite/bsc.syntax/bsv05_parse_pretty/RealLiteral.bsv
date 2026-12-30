// Real literals are printed as real literals that are read back.  One that
// overflows is infinite; no other literal has that value, so it is printed
// as a literal that overflows.
Real hundredth = 0.01;
Real millions = 12345678.9;
Real big = 1e309;
Real negBig = -1e309;
