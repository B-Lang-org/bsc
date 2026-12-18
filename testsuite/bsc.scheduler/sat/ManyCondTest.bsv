// Many pairs of conflicting method calls under different conditions, so that
// the scheduler asks the solver about many pairs of conditions in one module.
// Only the pairs whose conditions can be true together conflict.
//
// Most rules call the method for one value of x; three call it for a range
// of values and so overlap some of the others.

(* synthesize *)
module sysManyCondTest();
   Reg#(UInt#(4)) x <- mkReg(0);
   RWire#(UInt#(5)) w <- mkRWire;

   for (Integer i = 0; i < 12; i = i + 1)
      rule one_value;
         if (x == fromInteger(i)) w.wset(fromInteger(i));
      endrule

   rule range_8_to_9;
      if ((x > 7) && (x < 10)) w.wset(16);
   endrule

   rule range_below_5;
      if (x < 5) w.wset(17);
   endrule

   for (Integer i = 12; i < 16; i = i + 1)
      rule one_high_value;
         if (x == fromInteger(i)) w.wset(fromInteger(i));
      endrule

   rule range_above_13;
      if (x > 13) w.wset(18);
   endrule
endmodule

// A second module in the same compilation, whose solver queries start after
// the first module's are finished.

(* synthesize *)
module sysManyCondTest2();
   Reg#(UInt#(4)) y <- mkReg(0);
   RWire#(Bit#(1)) w <- mkRWire;

   rule low;
      if (y < 4) w.wset(0);
   endrule

   rule high;
      if (y > 11) w.wset(1);
   endrule

   rule middle;
      if ((y > 2) && (y < 9)) w.wset(0);
   endrule
endmodule
