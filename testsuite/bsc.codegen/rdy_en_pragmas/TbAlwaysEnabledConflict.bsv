// mkAEConflict (AlwaysEnabledConflict.bs, with its always_enabled conflict
// error demoted) has no EN ports, so a and b fire every cycle: any serial
// order adds 3 to c, the hardware adds 1.

import "BVI" mkAEConflict =
module vAEConflict (ReadOnly#(Bit#(8)));
   default_clock clk (CLK);
   default_reset rst (RST_N);
   method cur _read();
   schedule _read CF _read;
endmodule

(* synthesize *)
module sysTbAlwaysEnabledConflict ();
   ReadOnly#(Bit#(8)) dut <- vAEConflict;
   Reg#(Bit#(8)) cyc <- mkReg(0);
   Reg#(Bit#(8)) prev <- mkReg(0);

   rule step;
      prev <= dut;
      if (cyc > 0) begin
         $display("cycle %0d: c before = %0d, a;b or b;a gives %0d, hardware gives %0d",
                  cyc, prev, prev + 3, dut);
         if (dut != prev + 3)
            $display("UNSOUND: no serial execution of a and b gives %0d", dut);
      end
      cyc <= cyc + 1;
      if (cyc == 4) $finish(0);
   endrule
endmodule
