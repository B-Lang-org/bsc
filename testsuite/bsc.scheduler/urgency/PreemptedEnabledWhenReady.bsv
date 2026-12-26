interface TickIfc;
   method Action tick();
   method Bit#(8) total();
   method Bit#(8) ticks();
endinterface

// tick is enabled_when_ready, so it runs in every cycle where it is ready.
// The more urgent rule r conflicts with tick (both read and write n), so
// RDY_tick is !WILL_FIRE_RL_r, and tick must not run in the cycles where r
// fires (when x is odd).
(* synthesize *)
(* enabled_when_ready = "tick" *)
module mkPreemptedEnabledWhenReady(TickIfc);
   Reg#(Bit#(8)) x <- mkReg(0);
   Reg#(Bit#(8)) n <- mkReg(0);
   Reg#(Bit#(8)) m <- mkReg(0);

   (* descending_urgency = "r, tick" *)
   rule r (x[0] == 1);
      n <= n + 10;
      x <= x + 1;
   endrule

   rule s (x[0] == 0);
      x <= x + 1;
   endrule

   method Action tick();
      n <= n + 1;
      m <= m + 1;
   endmethod

   method Bit#(8) total() = n;
   method Bit#(8) ticks() = m;
endmodule

// tick runs only in the even cycles, so ticks rises every other cycle.
(* synthesize *)
module sysPreemptedEnabledWhenReady();
   TickIfc dut <- mkPreemptedEnabledWhenReady;
   Reg#(UInt#(4)) cycle <- mkReg(0);

   rule count;
      cycle <= cycle + 1;
   endrule

   rule call;
      dut.tick;
   endrule

   rule show (cycle < 8);
      $display("cycle %0d: n = %0d, ticks = %0d", cycle, dut.total, dut.ticks);
   endrule

   rule done (cycle == 8);
      $finish(0);
   endrule
endmodule
