import StmtFSM::*;

// Test that abort stops an mkFSM in every cycle after start,
// including the cycle right after it.
// mkFSM delays start by one cycle (start_reg), so an abort in the
// cycle after start must also cancel the start that is still waiting.

(* synthesize *)
module sysFSM_AbortAfterStart (Empty);

   Reg#(UInt#(8)) cyc <- mkReg(0);

   FSM fsm <- mkFSM(seq
      $display("%0d: s1", cyc);
      $display("%0d: s2", cyc);
      $display("%0d: s3", cyc);
      $display("%0d: s4", cyc);
   endseq);

   rule tick;
      cyc <= cyc + 1;
   endrule

   rule show_done (cyc <= 6 || (cyc >= 19 && cyc <= 22));
      $display("%0d: done = %b", cyc, fsm.done);
   endrule

   // abort 1 cycle after start: nothing runs, done is True again from cycle 3
   rule start1 (cyc == 1);  $display("%0d: start", cyc); fsm.start; endrule
   rule abort1 (cyc == 2);  $display("%0d: abort", cyc); fsm.abort; endrule

   // abort 2 cycles after start: s1 runs, nothing after it
   rule start2 (cyc == 10); $display("%0d: start", cyc); fsm.start; endrule
   rule abort2 (cyc == 12); $display("%0d: abort", cyc); fsm.abort; endrule

   // abort and start in the same cycle on an idle FSM: the FSM starts
   rule start3 (cyc == 20); $display("%0d: start", cyc); fsm.start; endrule
   rule abort3 (cyc == 20); $display("%0d: abort", cyc); fsm.abort; endrule

   rule finish (cyc == 30);
      $finish(0);
   endrule

endmodule
