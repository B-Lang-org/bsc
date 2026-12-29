// Regression test for RegTwo.bs:
// 1. RegTwoN/A/UN give setA priority over setB (if (ENA) D_INA else if (ENB)
//    D_INB), so setB < setA and setA/setB are SBR with themselves.  Previously
//    setA CF setB allowed rA (reads k, calls r.setA(1)) before rB (writes k,
//    calls r.setB(2)) in the same cycle, yielding r.get == 1 where atomic
//    rA;rB must yield 2.  Now the two rules conflict; the urgency attribute
//    makes rA fire first, so that the result does not depend on a choice of
//    the scheduler.
// 2. mkRegTwoU previously swapped _r.setB and _r.setA, giving setB priority
//    over setA instead of matching mkRegTwo.

import RegTwo::*;

(* synthesize *)
module sysRegTwoSchedule(Empty);
   RegTwo#(Bit#(8)) r <- mkRegTwo(0);
   RegTwo#(Bit#(8)) u <- mkRegTwoU;
   Reg#(Bool) d1 <- mkReg(False);
   Reg#(Bool) d2 <- mkReg(False);
   Reg#(Bool) du <- mkReg(False);
   Reg#(Bit#(8)) k <- mkReg(0);
   Reg#(Bit#(8)) sink <- mkReg(0);
   Reg#(UInt#(4)) cyc <- mkReg(0);

   (* descending_urgency = "rA, rB" *)
   rule rA (!d1);
      sink <= k;
      r.setA(1);
      d1 <= True;
   endrule

   rule rB (!d2);
      k <= 1;
      r.setB(2);
      d2 <= True;
   endrule

   rule initU (!du);
      u.setB(2);
      u.setA(1);
      du <= True;
   endrule

   rule done;
      cyc <= cyc + 1;
      if (cyc == 4) begin
         $display("r=%0d u=%0d sink=%0d", r.get, u.get, sink);
         $finish(0);
      end
   endrule
endmodule
