// Regression test for Counter.bs schedule annotations:
// 1. addA, addB, and setC are single-port methods and must conflict with
//    themselves (addA >< addA, addB >< addB, setC >< setC), while addA and
//    addB remain CF (addA <> addB) and fire together in the same cycle.
// 2. Counter.v computes (SETC ? DATA_C : q_state) + DATA_A + DATA_B, so setC
//    is sequenced before addA and addB (setC < [addA, addB]).
//
// Where the printed values depend on which rule of a conflicting pair fires
// first, descending_urgency names that rule, so the expected output does not
// depend on the compiler's choice.  The G0010 warnings that remain are for
// (up1, up2) and (dn1, dn2), which give the same values either way.

import Counter::*;

(* synthesize *)
module sysCounterSchedule(Empty);
   Counter#(8) c1 <- mkCounter(0);
   Counter#(8) c2 <- mkCounter(10);
   Counter#(8) c3 <- mkCounter(0);
   Counter#(8) c4 <- mkCounter(0);
   Counter#(8) c5 <- mkCounter(0);
   Counter#(8) c6 <- mkCounter(5);
   Counter#(8) c7 <- mkCounter(0);
   Reg#(Bool) d1a <- mkReg(False);
   Reg#(Bool) d1b <- mkReg(False);
   Reg#(Bool) d2a <- mkReg(False);
   Reg#(Bool) d2b <- mkReg(False);
   Reg#(Bool) d3a <- mkReg(False);
   Reg#(Bool) d3b <- mkReg(False);
   Reg#(Bit#(8)) seen3 <- mkReg(0);
   Reg#(Bool) d4a <- mkReg(False);
   Reg#(Bool) d4b <- mkReg(False);
   Reg#(Bit#(8)) k4 <- mkReg(0);
   Reg#(Bit#(8)) sink4 <- mkReg(0);
   Reg#(Bool) d5a <- mkReg(False);
   Reg#(Bool) d5b <- mkReg(False);
   Reg#(Bit#(8)) k5 <- mkReg(0);
   Reg#(Bit#(8)) sink5 <- mkReg(0);
   Reg#(UInt#(4)) cyc <- mkReg(0);

   // addA >< addA
   rule up1 (!d1a);
      c1.up;
      d1a <= True;
   endrule

   rule up2 (!d1b);
      c1.up;
      d1b <= True;
   endrule

   // addB >< addB
   rule dn1 (!d2a);
      c2.down;
      d2a <= True;
   endrule

   rule dn2 (!d2b);
      c2.down;
      d2b <= True;
   endrule

   // setC >< setC
   (* descending_urgency = "set1, set2" *)
   rule set1 (!d3a);
      c3.setC(5);
      d3a <= True;
   endrule

   rule set2 (!d3b);
      seen3 <= c3.value;
      c3.setC(7);
      d3b <= True;
   endrule

   // setC < addA: incFirst reads k4 and setSecond4 writes it, so incFirst would
   // have to add before the set.  The two rules must not fire in one cycle.
   (* descending_urgency = "incFirst, setSecond4" *)
   rule incFirst (!d4a);
      sink4 <= k4;
      c4.up;
      d4a <= True;
   endrule

   rule setSecond4 (!d4b);
      k4 <= 1;
      c4.setC(10);
      d4b <= True;
   endrule

   // setC < addB: the same with decFirst and setSecond5
   (* descending_urgency = "decFirst, setSecond5" *)
   rule decFirst (!d5a);
      sink5 <= k5;
      c5.down;
      d5a <= True;
   endrule

   rule setSecond5 (!d5b);
      k5 <= 1;
      c5.setC(10);
      d5b <= True;
   endrule

   // addA <> addB preserved: both fire in cyc == 1
   rule bothUp (cyc == 1);
      c6.inc(3);
   endrule

   rule bothDown (cyc == 1);
      c6.dec(1);
   endrule

   // setC < [addA, addB] lets all three fire in one cycle; the counter then
   // holds the set value plus both adds (20 + 3 - 1)
   rule setTogether (cyc == 2);
      c7.setC(20);
   endrule

   rule incTogether (cyc == 2);
      c7.inc(3);
   endrule

   rule decTogether (cyc == 2);
      c7.dec(1);
   endrule

   rule step (cyc < 4);
      cyc <= cyc + 1;
   endrule

   rule finish (cyc == 4);
      $display("c1=%0d c2=%0d c3=%0d seen3=%0d c4=%0d c5=%0d c6=%0d c7=%0d sinks=%0d,%0d",
               c1.value, c2.value, c3.value, seen3, c4.value, c5.value, c6.value,
               c7.value, sink4, sink5);
      $finish(0);
   endrule
endmodule
