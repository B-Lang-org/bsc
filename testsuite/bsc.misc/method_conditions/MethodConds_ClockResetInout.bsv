import Clocks::*;
import TriState::*;

// A design with an output clock, an output reset and an inout.  Each is
// made by a submodule, so its wires refer back to that submodule, and the
// conditional method call is in the domain of the new clock and reset.

interface ClockResetInout;
   interface Clock clk_out;
   interface Reset rst_out;
   interface Inout#(Bit#(16)) io;
endinterface

(* synthesize *)
module sysMethodConds_ClockResetInout (ClockResetInout);
   ClockDividerIfc div <- mkClockDivider(2);
   Clock clk2 = div.slowClock;

   MakeResetIfc mkr <- mkReset(1, True, clk2);
   Reset rst2 = mkr.new_rst;

   Reg#(Bit#(16)) rg <- mkReg(0, clocked_by clk2, reset_by rst2);

   Reg#(Bool) c1 <- mkReg(True, clocked_by clk2, reset_by rst2);
   Reg#(Bool) c2 <- mkReg(True, clocked_by clk2, reset_by rst2);

   TriState#(Bit#(16)) ts <- mkTriState(c1, rg, clocked_by clk2, reset_by rst2);

   rule r;
      if (c1)
         rg <= 0;
      else if (c2)
         rg <= ts;
   endrule

   interface clk_out = clk2;
   interface rst_out = rst2;
   interface io = ts.io;
endmodule
