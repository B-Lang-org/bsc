import RegFile::*;

// The arms of the if-else in the predicate of "test2" call rf.sub with
// different arguments, and each call is under a condition that contradicts
// its arm (shared1 calls rf.sub only when !a, but it is the arm for a).
// So "test2" does not use rf.sub at all, and has no conflict with "test1".

(* synthesize *)
module sysUseCondIfNoUse();

   Reg#(Bool) a <- mkRegU;
   RegFile#(Bit#(2), Bit#(32)) rf <- mkRegFileFull;
   Reg#(Bit#(2)) x <- mkRegU;
   Reg#(Bit#(2)) y <- mkRegU;
   Reg#(Bit#(32)) dest <- mkRegU;

   let shared1 = a ? 5 : rf.sub(x);
   let shared2 = a ? rf.sub(y) : 7;

   // keeps shared1 and shared2 as separate definitions
   rule test0;
      $display(shared1, shared2);
   endrule

   rule test1;
      rf.upd(0, 1);
   endrule

   rule test2 ((a ? shared1 : shared2) == 5);
      dest <= 0;
   endrule

endmodule
